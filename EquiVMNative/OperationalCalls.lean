import Ethereum.Theory.OpcodeLemmas
import Reasoning.DelegateCall
import Reasoning.ZeroValueMessage

namespace Ethereum.EVM

open Reasoning.Reach Reasoning.OperationalPrefix

/-- The target supplies executable code (including fork-specific resolution),
while the owner supplies the child's storage and address context. -/
structure OperationalCallRequest where
  accounts : AccountMap
  original : AccountMap
  substate : Substate
  target : AccountAddress
  owner : AccountAddress
  executable : ToExecute
  source : AccountAddress
  origin : AccountAddress
  gas : UInt256
  gasPrice : UInt256
  contextValue : UInt256
  input : ByteArray
  depth : Fin 1025
  header : BlockHeader
  blobs : List ByteArray
  blocks : ProcessedBlocks
  writable : Bool

/-- Neither supported instruction transfers value. DELEGATECALL may inherit
nonzero apparent value, which is independently passed as `contextValue`. -/
def OperationalCallRequest.reply (fork : Fork) (r : OperationalCallRequest) :
    AccountMap × UInt256 × Substate × Bool × ByteArray :=
  Θ fork r.accounts r.original r.substate r.source r.origin r.owner r.executable r.gas
    r.gasPrice ⟨0⟩ r.contextValue r.input r.depth r.header r.blobs r.blocks r.writable

/-- Bytecode child context; use with a proof that `executable = .Code code`. -/
abbrev OperationalCallRequest.codeEnv (r : OperationalCallRequest) (code : ByteArray) :
    ExecutionEnv :=
  codeMessageEnv r.source r.origin r.owner code r.gasPrice r.contextValue r.input r.depth
    r.header r.blobs r.blocks r.writable

/-- Exact initial cursor of the bytecode execution in `Ξ`. Its existence does
not depend on child success or on whether the outer execution commits. -/
def OperationalCallRequest.codeEntry (r : OperationalCallRequest) (code : ByteArray) :
    State :=
  { (default : State) with
    accountMap := r.accounts
    σ₀ := r.original
    substate := r.substate
    executionEnv := r.codeEnv code
    machineState.gasAvailable := .ofUInt256 r.gas }

theorem OperationalCallRequest.reply_code {fork : Fork} {r : OperationalCallRequest}
    {code : ByteArray} (h : r.executable = .Code code) :
    r.reply fork =
      match X fork (r.gas.toNat + 1) (D_J code 0) (r.codeEntry code) with
      | .error _ => (r.accounts, ⟨0⟩, r.substate, false, .empty)
      | .ok (.revert left output) => (r.accounts, left, r.substate, false, output)
      | .ok (.success post output) =>
        if post.accountMap.isEmpty then
          (r.accounts, post.machineState.gasAvailable.toUInt256, r.substate, false, output)
        else
          (post.accountMap, post.machineState.gasAvailable.toUInt256, post.substate, true, output) := by
  rw [OperationalCallRequest.reply, h, theta_zero_value_code]
  rw [Ξ]
  unfold OperationalCallRequest.codeEntry
  cases X fork (r.gas.toNat + 1) (D_J code 0)
    { (default : State) with
      accountMap := r.accounts
      σ₀ := r.original
      substate := r.substate
      executionEnv := r.codeEnv code
      machineState.gasAvailable := .ofUInt256 r.gas } with
  | error => rfl
  | ok result => cases result <;> rfl

structure OperationalCall where
  opcode : Operation
  request : OperationalCallRequest
  reply : AccountMap × UInt256 × Substate × Bool × ByteArray
  next : State

private def observeArgs (fork : Fork) (s : State) (delegate : Bool)
    (gas target inOffset inSize outOffset outSize : UInt256) (rest : List UInt256) :
    Option OperationalCall := do
  let opcode := if delegate then Operation.DELEGATECALL else .CALL
  let env := s.executionEnv
  let target := AccountAddress.ofUInt256 target
  let owner := if delegate then env.codeOwner else target
  let source := AccountAddress.ofUInt256 (UInt256.ofNat (if delegate then env.source else env.codeOwner))
  let memoryCost := memoryExpansionCost s opcode
  if s.machineState.gasAvailable.toNat < memoryCost then none else
  let available := s.machineState.gasAvailable.subNat memoryCost
  let charged := {s.machineState with gasAvailable := available}
  let cost := Ccall fork target owner ⟨0⟩ gas s.accountMap charged s.substate
  if available.toNat < cost then none else
  if rest.length + 1 > 1024 then none else
  if env.depth < 1024 then
    let req : OperationalCallRequest := {
      accounts := s.accountMap, original := s.σ₀
      substate := callSubstate fork s.accountMap target s.substate
      target, owner, executable := toExecute fork s.accountMap target
      source, origin := env.sender
      gas := UInt256.ofNat (Ccallgas fork target owner ⟨0⟩ gas s.accountMap
        {charged with execLength := charged.execLength + 1} s.substate)
      gasPrice := UInt256.ofNat env.gasPrice
      contextValue := if delegate then env.weiValue else ⟨0⟩
      input := s.machineState.memory.readWithPadding inOffset.toNat inSize.toNat
      depth := env.depth + 1, header := env.header, blobs := env.blobVersionedHashes
      blocks := env.blocks, writable := env.perm }
    let reply := req.reply fork
    let (accounts, left, accrued, ok, output) := reply
    let next : State := { s with
      accountMap := accounts, substate := accrued
      machineState := { s.machineState with
        stack := (if !ok then ⟨0⟩ else ⟨1⟩) :: rest
        pc := s.machineState.pc + ⟨1⟩
        memory := output.write 0 s.machineState.memory outOffset.toNat
          (min outSize (UInt256.ofNat output.size)).toNat
        returnData := output
        gasAvailable := available.subNat (cost - left.toNat)
        execLength := s.machineState.execLength + 1
        activeWords := UInt256.ofNat (MachineState.M
          (MachineState.M s.machineState.activeWords.toNat inOffset.toNat inSize.toNat)
          outOffset.toNat outSize.toNat) } }
    some ⟨opcode, req, reply, next⟩
  else none

/-- Observe an actual zero-value CALL or DELEGATECALL at this cursor. `none`
also covers native preflight rejection or a depth limit (no `Θ` invocation).
A returned observation does not require the child to succeed. Upstream reach
must be supplied separately by the public replay consumer; possession of a
cursor or equality of endpoint results does not establish occurrence. -/
def observeCall (fork : Fork) (cursor : State) : Option OperationalCall :=
  match decode cursor.executionEnv.code cursor.machineState.pc, cursor.machineState.stack with
  | some (.CALL, none), gas :: target :: value :: i :: n :: o :: m :: rest =>
    if value = ⟨0⟩ then observeArgs fork cursor false gas target i n o m rest else none
  | some (.DELEGATECALL, none), gas :: target :: i :: n :: o :: m :: rest =>
    observeArgs fork cursor true gas target i n o m rest
  | _, _ => none

private theorem observeArgs_delegate {fork : Fork} {s : State}
    {gas target i n o m : UInt256} {rest : List UInt256} {obs : OperationalCall}
    (h : observeArgs fork s true gas target i n o m rest = some obs) :
    let a : DelegateCall := ⟨gas, target, i, n, o, m⟩
    a.upfrontCost fork s ≤ s.machineState.gasAvailable.toNat ∧
      s.executionEnv.depth.val < 1024 ∧ rest.length + 1 ≤ 1024 ∧
      obs.reply = obs.request.reply fork ∧ obs.reply = a.child fork s ∧
      obs.next = a.update fork s rest obs.reply := by
  let a : DelegateCall := ⟨gas, target, i, n, o, m⟩
  simp only [observeArgs, if_true] at h
  iterate 4
    split at h <;> try contradiction
  rename_i memoryEnough gasEnough fits depth
  have remaining : ¬ (s.machineState.gasAvailable.subNat (memoryExpansionCost s .DELEGATECALL)).toNat <
      a.callCost fork s := gasEnough
  rw [Sat256.subNat_toNat] at remaining
  have affordable : a.upfrontCost fork s ≤ s.machineState.gasAvailable.toNat := by
    unfold DelegateCall.upfrontCost
    omega
  cases h
  refine ⟨affordable, depth, by omega, rfl, ?_, ?_⟩
  · simp only [OperationalCallRequest.reply, DelegateCall.child, DelegateCall.childGas,
      DelegateCall.expanded, DelegateCall.targetAddress, AccountAddress.ofUInt256_ofNat]
  · have flag (ok : Bool) : (if !ok then (⟨0⟩ : UInt256) else ⟨1⟩) = if ok then ⟨1⟩ else ⟨0⟩ := by
      cases ok <;> rfl
    simp only [DelegateCall.update, DelegateCall.outCursor, Cursor.ofState, DelegateCall.callCost,
      DelegateCall.expanded, DelegateCall.targetAddress, flag]

private theorem observeArgs_sound {fork : Fork} {s : State} {delegate : Bool}
    {gas target i n o m : UInt256} {rest : List UInt256} {obs : OperationalCall}
    (dec : decode s.executionEnv.code s.machineState.pc =
      some (if delegate then .DELEGATECALL else .CALL, none))
    (stk : s.machineState.stack = gas :: target ::
      (if delegate then i :: n :: o :: m :: rest else ⟨0⟩ :: i :: n :: o :: m :: rest))
    (h : observeArgs fork s delegate gas target i n o m rest = some obs) :
    obs.reply = obs.request.reply fork ∧
      Xstep fork (D_J s.executionEnv.code 0) s = .ok (obs.next, none) := by
  have zeroLe : ∀ b : UInt256, (⟨0⟩ : UInt256) ≤ b := fun _ => Fin.zero_le _
  have notLtZero : ∀ b : UInt256, ¬ b < (⟨0⟩ : UInt256) := fun _ => Fin.not_lt_zero _
  cases delegate <;> simp only [Bool.false_eq_true, if_false, if_true] at dec stk h
  · rw [step_call s dec, stk]
    simp only [observeArgs, Bool.false_eq_true, if_false] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i memoryEnough gasEnough fits depth
    have fits' : ¬ (gas :: target :: (⟨0⟩ : UInt256) :: i :: n :: o :: m :: rest).length - 7 + 1 > 1024 := by
      simp only [List.length_cons]; omega
    have depthNe : (s.executionEnv.depth == 1024) = false := beq_eq_false_iff_ne.mpr (ne_of_lt depth)
    cases h
    exact ⟨rfl, by simp only [if_neg memoryEnough, if_neg gasEnough, if_neg fits',
      ne_self_iff_false, and_false, if_false, zeroLe, depth, and_true, if_true,
      notLtZero, decide_false, depthNe, Bool.or_false, OperationalCallRequest.reply]; rfl⟩
  · obtain ⟨enough, depth, fits, reply, child, next⟩ := observeArgs_delegate h
    have step := (DelegateCall.mk gas target i n o m).xstep (fork := fork) rfl dec stk depth fits
    rw [if_neg (Nat.not_lt_of_ge enough), ← child, ← next] at step
    exact ⟨reply, step⟩

/-- The extracted request is evaluated by the pinned `Θ`, and its result is
paired with the native ordinary successor of this exact cursor. -/
theorem observeCall_sound {fork : Fork} {cursor : State} {obs : OperationalCall}
    (h : observeCall fork cursor = some obs) :
    obs.reply = obs.request.reply fork ∧
      Xstep fork (D_J cursor.executionEnv.code 0) cursor = .ok (obs.next, none) := by
  unfold observeCall at h
  split at h
  · rename_i gas target value i n o m rest dec stk
    split at h <;> try contradiction
    subst value
    exact observeArgs_sound (delegate := false) dec stk h
  · rename_i gas target i n o m rest dec stk
    exact observeArgs_sound (delegate := true) dec stk h
  · contradiction

/-- Exact ordinary successor of an observed CALL or DELEGATECALL. The status
word replaces the instruction's operands, leaving the rest of the stack intact.
The original map and execution environment are those of this cursor, not a
claim that the cursor is reachable from any particular parent. -/
structure OperationalCall.Successor (obs : OperationalCall) (cursor : State) : Prop where
  accountMap : obs.next.accountMap = obs.reply.1
  substate : obs.next.substate = obs.reply.2.2.1
  returnData : obs.next.machineState.returnData = obs.reply.2.2.2.2
  original : obs.next.σ₀ = cursor.σ₀
  environment : obs.next.executionEnv = cursor.executionEnv
  pc : obs.next.machineState.pc = cursor.machineState.pc + ⟨1⟩
  statusStack : obs.next.machineState.stack =
    (if !obs.reply.2.2.2.1 then ⟨0⟩ else ⟨1⟩) ::
      cursor.machineState.stack.drop (if obs.opcode = .DELEGATECALL then 6 else 7)

private theorem observeArgs_successor {fork : Fork} {cursor : State} {delegate : Bool}
    {gas target i n o m : UInt256} {rest : List UInt256} {obs : OperationalCall}
    (stack : cursor.machineState.stack = gas :: target ::
      (if delegate then i :: n :: o :: m :: rest else ⟨0⟩ :: i :: n :: o :: m :: rest))
    (h : observeArgs fork cursor delegate gas target i n o m rest = some obs) :
    obs.Successor cursor := by
  cases delegate <;> simp only [observeArgs, Bool.false_eq_true, if_false, if_true] at h
  all_goals
    iterate 4
      split at h <;> try contradiction
    cases h
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    simp only [stack, Bool.false_eq_true, if_false, if_true,
      show Operation.CALL ≠ .DELEGATECALL from by decide, List.drop_succ_cons, List.drop_zero]

theorem observeCall_successor {fork : Fork} {cursor : State} {obs : OperationalCall}
    (h : observeCall fork cursor = some obs) : obs.Successor cursor := by
  unfold observeCall at h
  split at h
  · rename_i gas target value i n o m rest dec stack
    split at h <;> try contradiction
    subst value
    exact observeArgs_successor (delegate := false) stack h
  · rename_i gas target i n o m rest dec stack
    exact observeArgs_successor (delegate := true) stack h
  · contradiction

/-- The native instruction, call context and exact input range of a returned
observation. `target` resolves executable code; only a plain CALL also uses
that address as the child storage owner. -/
structure OperationalCall.Context (obs : OperationalCall) (cursor : State) : Prop where
  instruction : decode cursor.executionEnv.code cursor.machineState.pc = some (obs.opcode, none)
  source : obs.request.source = if obs.opcode = .DELEGATECALL then
    AccountAddress.ofUInt256 (UInt256.ofNat cursor.executionEnv.source) else cursor.executionEnv.codeOwner
  owner : obs.request.owner = if obs.opcode = .DELEGATECALL then
    cursor.executionEnv.codeOwner else obs.request.target
  contextValue : obs.request.contextValue = if obs.opcode = .DELEGATECALL then
    cursor.executionEnv.weiValue else ⟨0⟩
  operands : ∃ target offset size : UInt256,
    ((obs.opcode = .CALL ∧ ∃ gas outOffset outSize rest,
        cursor.machineState.stack = gas :: target :: ⟨0⟩ :: offset :: size :: outOffset :: outSize :: rest) ∨
      (obs.opcode = .DELEGATECALL ∧ ∃ gas outOffset outSize rest,
        cursor.machineState.stack = gas :: target :: offset :: size :: outOffset :: outSize :: rest)) ∧
    obs.request.target = AccountAddress.ofUInt256 target ∧
    obs.request.input = cursor.machineState.memory.readWithPadding offset.toNat size.toNat

theorem observeCall_context {fork : Fork} {cursor : State} {obs : OperationalCall}
    (h : observeCall fork cursor = some obs) : obs.Context cursor := by
  unfold observeCall at h
  split at h
  · rename_i gas target value i n o m rest dec stk
    split at h <;> try contradiction
    subst value
    simp only [observeArgs, Bool.false_eq_true, if_false] at h
    iterate 4
      split at h <;> try contradiction
    cases h
    refine ⟨dec, ?_, ?_, ?_, target, i, n, .inl ⟨rfl, gas, o, m, rest, stk⟩, rfl, rfl⟩
    · simpa only [show Operation.CALL ≠ .DELEGATECALL from by decide, if_false] using
        AccountAddress.ofUInt256_ofNat cursor.executionEnv.codeOwner
    · simp [show Operation.CALL ≠ .DELEGATECALL from by decide]
    · simp [show Operation.CALL ≠ .DELEGATECALL from by decide]
  · rename_i gas target i n o m rest dec stk
    simp only [observeArgs, if_true] at h
    iterate 4
      split at h <;> try contradiction
    cases h
    exact ⟨dec, if_pos rfl |>.symm, if_pos rfl |>.symm, if_pos rfl |>.symm,
      target, i, n, .inr ⟨rfl, gas, o, m, rest, stk⟩, rfl, rfl⟩
  · contradiction

/-- Convert a selected delegate observation with a native prefix to EquiVM's
occurrence certificate, retaining the very same reply and successor. -/
theorem observeCall_delegate_occurs {fork code steps} {start cursor : State} {obs : OperationalCall}
    (path : Reached fork (D_J code 0) steps (start.machineState.gasAvailable.toNat + 1) start
      (start.machineState.gasAvailable.toNat + 1 - steps) cursor)
    (installed : start.executionEnv.code = code)
    (opcode : obs.opcode = .DELEGATECALL)
    (observed : observeCall fork cursor = some obs) :
    ∃ (a : DelegateCall) (tail : List UInt256),
      a.Occurred fork code start.executionEnv start.machineState.gasAvailable start cursor obs.next
        (Cursor.ofState cursor) steps
        (start.machineState.gasAvailable.toNat - cursor.machineState.gasAvailable.toNat) tail obs.reply := by
  have context := observeCall_context observed
  have decoded := context.instruction
  rw [opcode] at decoded
  obtain ⟨target, i, n, operands, _, _⟩ := context.operands
  rcases operands with ⟨call, _, _, _, _, _⟩ | ⟨_, gas, o, m, tail, stack⟩
  · rw [opcode] at call
    contradiction
  let a : DelegateCall := ⟨gas, target, i, n, o, m⟩
  have args : observeArgs fork cursor true gas target i n o m tail = some obs := by
    simpa only [observeCall, decoded, stack] using observed
  obtain ⟨affordable, depth, fits, _, reply, next⟩ := observeArgs_delegate args
  have gasSpent := path.gas
  let cost := start.machineState.gasAvailable.toNat - cursor.machineState.gasAvailable.toNat
  have charged : cursor.machineState.gasAvailable = start.machineState.gasAvailable.subNat cost :=
    Sat256.ext (by rw [Sat256.subNat_toNat]; dsimp only [cost]; omega)
  have enough : cost + a.upfrontCost fork cursor ≤ start.machineState.gasAvailable.toNat := by
    dsimp only [cost]
    change a.upfrontCost fork cursor ≤ cursor.machineState.gasAvailable.toNat at affordable
    omega
  refine ⟨a, tail, ?_⟩
  rw [next, reply]
  exact a.fundedAt path installed rfl charged (by omega) decoded stack depth fits enough

/-- Projection of a native observation at a CALL opcode. The request starts
at the cursor's map, and the instruction's successor carries the reply map. -/
theorem observeCall_call_frame {fork : Fork} {cursor : State} {obs : OperationalCall}
    (dec : decode cursor.executionEnv.code cursor.machineState.pc = some (.CALL, none))
    (h : observeCall fork cursor = some obs) :
    obs.opcode = .CALL ∧ obs.request.contextValue = ⟨0⟩ ∧
      obs.request.source = cursor.executionEnv.codeOwner ∧
      obs.request.accounts = cursor.accountMap ∧ obs.next.accountMap = obs.reply.1 ∧
      obs.request.executable = toExecute fork cursor.accountMap obs.request.owner ∧
      obs.request.depth = cursor.executionEnv.depth + 1 ∧
      obs.request.writable = cursor.executionEnv.perm := by
  unfold observeCall at h
  rw [dec] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  unfold observeArgs at h
  simp only [Bool.false_eq_true, if_false] at h
  iterate 4
    split at h <;> try contradiction
  cases h
  exact ⟨rfl, rfl, AccountAddress.ofUInt256_ofNat _, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact zero-CALL argument and result stack projection. -/
theorem observeCall_zero_call_args {fork : Fork} {cursor : State} {obs : OperationalCall}
    {gas target i n o m : UInt256} {rest : List UInt256}
    (dec : decode cursor.executionEnv.code cursor.machineState.pc = some (.CALL, none))
    (stack : cursor.machineState.stack = gas :: target :: ⟨0⟩ :: i :: n :: o :: m :: rest)
    (h : observeCall fork cursor = some obs) :
    obs.request.owner = AccountAddress.ofUInt256 target ∧
      obs.request.input = cursor.machineState.memory.readWithPadding i.toNat n.toNat ∧
      obs.next.machineState.pc = cursor.machineState.pc + ⟨1⟩ ∧
      obs.next.machineState.stack = (if !obs.reply.2.2.2.1 then ⟨0⟩ else ⟨1⟩) :: rest := by
  simp only [observeCall, dec, stack, if_true] at h
  unfold observeArgs at h
  simp only [Bool.false_eq_true, if_false] at h
  iterate 4
    split at h <;> try contradiction
  cases h
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Lack of an observation at an exact zero-CALL either faults or produces
the native failure flag without invoking a child (depth limit). -/
theorem observeCall_zero_call_none {fork : Fork} {cursor : State}
    {gas target i n o m : UInt256} {rest : List UInt256}
    (dec : decode cursor.executionEnv.code cursor.machineState.pc = some (.CALL, none))
    (stack : cursor.machineState.stack = gas :: target :: ⟨0⟩ :: i :: n :: o :: m :: rest)
    (h : observeCall fork cursor = none) :
    (∃ err, Xstep fork (D_J cursor.executionEnv.code 0) cursor = .error err) ∨
    ∃ next, Xstep fork (D_J cursor.executionEnv.code 0) cursor = .ok (next, none) ∧
      next.machineState.pc = cursor.machineState.pc + ⟨1⟩ ∧ next.machineState.stack = ⟨0⟩ :: rest := by
  simp only [observeCall, dec, stack, if_true] at h
  unfold observeArgs at h
  simp only [Bool.false_eq_true, if_false] at h
  rw [step_call _ dec, stack]
  dsimp only
  split at h
  · exact Or.inl ⟨_, if_pos ‹_›⟩
  · rw [if_neg ‹_›]
    split at h
    · exact Or.inl ⟨_, if_pos ‹_›⟩
    · rw [if_neg ‹_›]
      split at h
      · exact Or.inl ⟨_, if_pos (by simp only [List.length_cons]; omega)⟩
      · rw [if_neg (show ¬ _ > 1024 from by simp only [List.length_cons]; omega)]
        split at h <;> try contradiction
        simp only [ne_self_iff_false, and_false, if_false, ‹¬ cursor.executionEnv.depth < 1024›, Bool.not_false,
          Bool.true_or, if_true]
        exact Or.inr ⟨_, rfl, rfl, rfl⟩

end Ethereum.EVM
