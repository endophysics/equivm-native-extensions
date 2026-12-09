import Ethereum.Theory.StaticStorage
import Reasoning.Stepping
import Reasoning.ZeroValueMessage

namespace Ethereum.EVM

open Reasoning.Theory

/-- The state of an account observable by storage and bytecode reads;
balance and nonce changes are deliberately not part of this frame. -/
abbrev AccountStaticAt (before after : AccountMap) (owner : AccountAddress) : Prop :=
  (before.getD owner default).storage = (after.getD owner default).storage ∧
  (before.getD owner default).tstorage = (after.getD owner default).tstorage ∧
  (before.getD owner default).code = (after.getD owner default).code

theorem AccountStaticAt.trans {a b c : AccountMap} {owner : AccountAddress}
    (ab : AccountStaticAt a b owner) (bc : AccountStaticAt b c owner) : AccountStaticAt a c owner :=
  ⟨ab.1.trans bc.1, ab.2.1.trans bc.2.1, ab.2.2.trans bc.2.2⟩

private theorem sendEthCreate_staticState (destination source : AccountAddress) (value : UInt256)
    (committed : Bool) (accounts : AccountMap) : accountStaticStateEq accounts (sendEthCreate destination source value committed accounts) := by
  cases committed
  · exact accountStaticStateEq_refl accounts
  cases present : accounts.get? source with
  | none => rw [sendEthCreate_true_get?_none _ _ _ _ present]; exact accountStaticStateEq_refl accounts
  | some sender =>
    rw [sendEthCreate_true_get?_some _ _ _ _ _ present]
    let debited := accounts.insert source { sender with balance := sender.balance - value }
    let old := accounts.getD destination default
    let allocated : Account := { old with nonce := old.nonce + ⟨1⟩, balance := value + old.balance }
    have left := accountStaticStateEq_of_storage_code (accountStorageStateEq_debit_if_present accounts source value)
      (accountCodeStateEq_debit_if_present accounts source value)
    change accountStaticStateEq accounts (match accounts.get? source with
      | none => accounts
      | some a => accounts.insert source {a with balance := a.balance - value}) at left
    rw [present] at left
    change accountStaticStateEq accounts debited at left
    exact accountStaticStateEq_trans left (accountStaticStateEq_of_storage_code
      (accountStorageStateEq_insert_preserve debited destination allocated (left destination).1 (left destination).2.1)
      (accountCodeStateEq_insert_preserve debited destination allocated (left destination).2.2))

set_option maxHeartbeats 1200000 in
/-- With no bytes at PC zero the native instruction resolves to STOP. -/
theorem xi_empty_code {fork : Fork} (accounts original : AccountMap) (gas : UInt256) (incoming : Substate)
    (env : ExecutionEnv) (empty : env.code = .empty) :
    Ξ fork accounts original gas incoming env = .ok (.success (accounts, gas, incoming) .empty) := by
  let start := initState accounts original (.ofUInt256 gas) incoming env
  have noneAt : decode env.code (default : State).machineState.pc = none := by
    change decode env.code ⟨0⟩ = none
    rw [empty]
    decide
  have stepped : Xstep fork (D_J env.code 0) start = .ok (stStop start, .some (.success, .empty)) := by
    have emptyStack : (default : State).machineState.stack.length = 0 := rfl
    simp [Xstep, Z, δ, noneAt, memoryExpansionCost, memoryExpansionCost.μᵢ', C',
      InstructionGasGroups.Wcopy, InstructionGasGroups.Wextaccount, InstructionGasGroups.Wzero,
      initState, start, emptyStack, GasConstants.Gzero, α, Operation.isCreate, bind, Except.bind]
    unfold step
    simp [MachineState.setReturnData, stStop]
  have halted : X fork (gas.toNat + 1) (D_J env.code 0) start = .ok (.success (stStop start) .empty) := by
    rw [X, stepped]
    rfl
  rw [Ξ]
  change (do
    let result ← X fork (gas.toNat + 1) (D_J env.code 0) start
    match result with
    | .success s out => Except.ok (ExecutionResult.success (s.accountMap, s.machineState.gasAvailable.toUInt256, s.substate) out)
    | .revert g out => Except.ok (ExecutionResult.revert g out)) = _
  rw [halted]
  simp [bind, Except.bind, stStop, start, initState, Sat256.subNat_zero]
  rfl

/-- A message that actually resolves to empty code can transfer value, but
cannot change any account's persistent storage, transient storage or code. -/
theorem theta_empty_code_staticState {fork before original incoming sender origin target gas price value context input depth head blobs blocks writable} :
    accountStaticStateEq before
      (Θ fork before original incoming sender origin target (.Code .empty) gas price value context input depth head blobs blocks writable).1 := by
  have post : (Θ fork before original incoming sender origin target (.Code .empty) gas price value context input depth head blobs blocks writable).1 =
      if sendEth target sender value true before == ∅ then before else sendEth target sender value true before := by
    let transferred := sendEth target sender value true before
    let child := codeMessageEnv sender origin target .empty price context input depth head blobs blocks writable
    let result : AccountMap × UInt256 × Substate × ByteArray := match Ξ fork transferred original gas incoming child with
      | .error _ => (∅, ⟨0⟩, incoming, .empty)
      | .ok (.revert left out) => (∅, left, incoming, out)
      | .ok (.success (post, left, accrued) out) => (post, left, accrued, out)
    have resultMap : result.1 = transferred := by
      dsimp only [result]
      rw [xi_empty_code transferred original gas incoming child rfl]
    unfold Θ
    change (if result.1 == ∅ then before else result.1) = _
    exact congrArg (fun accounts : AccountMap => if accounts == ∅ then before else accounts) resultMap
  rw [post]
  split
  · exact accountStaticStateEq_refl before
  · exact sendEth_accountStaticStateEq _ _ _ _ _

private theorem theta_code_free_target {fork before original incoming sender origin owner gas price value context input depth head blobs blocks writable after left accrued success out}
    (called : Θ fork before original incoming sender origin owner (toExecute fork before owner) gas price value context input
      depth head blobs blocks writable = (after, left, accrued, success, out))
    (empty : (before.getD owner default).code = .empty) : accountStaticStateEq before after := by
  by_cases precompiled : owner ∈ π fork
  · rw [show toExecute fork before owner = .Precompiled owner by simp [toExecute, precompiled]] at called
    exact accountStaticStateEq_of_precompiled_Theta called
  · have code : toExecute fork before owner = .Code .empty := by
      simp only [toExecute, precompiled, if_false]
      simp only [Std.ExtTreeMap.getD_eq_getD_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?] at empty
      cases present : before.get? owner with
      | none => rfl
      | some account =>
        rw [present, Option.getD_some] at empty
        change ToExecute.Code (delegatedCode fork before account.code) = _
        rw [empty, delegatedCode]
        split <;> rfl
    rw [code] at called
    have states : (Θ fork before original incoming sender origin owner (.Code .empty) gas price value context input
        depth head blobs blocks writable).1 = after := congrArg Prod.fst called
    rw [← states]
    exact theta_empty_code_staticState

private theorem AccountStaticAt.of_consistent_step {owner : AccountAddress} {before after : AccountMap}
    (step : account_change_consistent owner before after)
    (empty : (before.getD owner default).code = .empty) (live : (before.getD owner default).storage ≠ ∅) :
    AccountStaticAt before after owner := by
  cases step with
  | unchanged unchanged =>
    cases unchanged with
    | null absent =>
      exact (live (by simp [Std.ExtTreeMap.getD_eq_getD_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?, absent]; rfl)).elim
    | empty acc present _ _ storage =>
      exact (live (by simpa only [Std.ExtTreeMap.getD_eq_getD_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?, present,
        Option.getD_some] using storage)).elim
    | present old new hOld hNew _ code persistent transient _ =>
      simpa only [AccountStaticAt, Std.ExtTreeMap.getD_eq_getD_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?, hOld, hNew,
        Option.getD_some] using And.intro persistent (And.intro transient code)
  | init_dead dead =>
    unfold account_dead at dead
    cases found : before.get? owner with
    | none => exact (live (by simp [Std.ExtTreeMap.getD_eq_getD_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?, found]; rfl)).elim
    | some acc =>
      rw [found] at dead
      exact (live (by simpa only [Std.ExtTreeMap.getD_eq_getD_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?, found,
        Option.getD_some] using eq_of_beq dead.2.2)).elim
  | call_prelude => exact sendEth_accountStaticStateEq _ _ _ _ _ owner
  | create_prelude => exact sendEthCreate_staticState _ _ _ _ _ owner
  | by_own_code called =>
    rename_i entry original incoming accrued sender origin gas gasLeft price value context input output depth header blobs blocks writable status fork
    have transfers := sendEth_accountStaticStateEq owner sender value status entry owner
    have after := theta_code_free_target called (transfers.2.2.trans empty) owner
    exact ⟨transfers.1.symm.trans after.1, transfers.2.1.symm.trans after.2.1, transfers.2.2.symm.trans after.2.2⟩
  | by_own_code_from_start called => exact theta_code_free_target called empty owner

/-- Project the native locality certificate onto the still code-free, nonempty
storage of an account. No premise on the callback's return data or behavior. -/
theorem account_changes_keep_code_free_storage {owner : AccountAddress} {before after : AccountMap}
    (history : account_changes_consistent owner before after)
    (empty : (before.getD owner default).code = .empty) (live : (before.getD owner default).storage ≠ ∅) :
    AccountStaticAt before after owner := by
  induction history with
  | refl => exact ⟨rfl, rfl, rfl⟩
  | tail _ step ih =>
    have frame := AccountStaticAt.of_consistent_step step (ih.2.2.symm.trans empty) (fun gone => live (ih.1.trans gone))
    exact ih.trans frame

/-- In a native message, initialized storage at a code-free account cannot be
changed by foreign storage operations or by a call back to the code-free owner. -/
theorem theta_keeps_code_free_storage {fork before original incoming sender origin target gas price value context input depth head blobs blocks writable after left accrued success out}
    (called : Θ fork before original incoming sender origin target (toExecute fork before target) gas price value context input
      depth head blobs blocks writable = (after, left, accrued, success, out))
    (owner : AccountAddress) (empty : (before.getD owner default).code = .empty)
    (live : (before.getD owner default).storage ≠ ∅) : AccountStaticAt before after owner :=
  account_changes_keep_code_free_storage (account_changes_consistent_of_Theta _ _ _ _ _ _ called owner) empty live

end Ethereum.EVM
