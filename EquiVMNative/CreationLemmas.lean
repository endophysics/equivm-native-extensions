import Reasoning.Stepping
import Std.Data.ExtTreeMap.Lemmas

namespace Ethereum.EVM

open Reasoning.Theory

/-- Failed creation restores the entry account map, including the creator nonce
already incremented by the caller, but need not restore the accrued substate. -/
theorem lambda_failure_rolls_back {fork : Fork}
    {accounts original final : AccountMap} {substate finalSubstate : Substate}
    {creator origin deployed : AccountAddress} {gas gasLeft price value : UInt256}
    {initcode output : ByteArray} {depth : Fin 1025} {salt : Option ByteArray}
    {header : BlockHeader} {blobs : List ByteArray} {blocks : ProcessedBlocks}
    {writable : Bool}
    (failed : Lambda fork accounts original substate creator origin gas price value
      initcode depth salt header blobs blocks writable =
        (deployed, final, gasLeft, finalSubstate, false, output)) :
    final = accounts := by
  unfold Lambda at failed
  simp only at failed
  split at failed
  · exact (congrArg (fun result => result.2.1) failed).symm
  · exact (congrArg (fun result => result.2.1) failed).symm
  · simp only [Prod.mk.injEq] at failed
    obtain ⟨_, stored, _, _, status, _⟩ := failed
    rw [Bool.not_eq_false'] at status
    rw [if_pos status] at stored
    exact stored.symm

/-- A successful zero-endowment creation into a fresh address ran the supplied
initcode at that address and installed the bytes it returned, on top of its
actual post-constructor map. The input map is after the creator nonce update. -/
theorem lambda_zero_value_fresh_success {fork : Fork}
    {accounts original final : AccountMap} {substate finalSubstate : Substate}
    {creator origin deployed : AccountAddress} {creatorAccount : Account}
    {gas gasLeft price : UInt256} {initcode output : ByteArray} {depth : Fin 1025}
    {salt : Option ByteArray} {header : BlockHeader} {blobs : List ByteArray}
    {blocks : ProcessedBlocks} {writable : Bool}
    (registered : accounts.get? creator = some creatorAccount) (fresh : accounts.get? deployed = none)
    (succeeded : Lambda fork accounts original substate creator origin gas price ⟨0⟩
      initcode depth salt header blobs blocks writable =
        (deployed, final, gasLeft, finalSubstate, true, output)) :
    ∃ (env : ExecutionEnv) (entrySubstate : Substate) (constructorPost : AccountMap)
      (remaining : UInt256) (accrued : Substate) (runtime : ByteArray),
      env.code = initcode ∧ env.weiValue = ⟨0⟩ ∧ env.codeOwner = deployed ∧ env.perm = writable ∧
      env.source = creator ∧ env.depth = depth ∧
      Ξ fork (accounts.insert deployed { (default : Account) with nonce := ⟨1⟩ }) original gas entrySubstate env =
        .ok (.success (constructorPost, remaining, accrued) runtime) ∧
      final = constructorPost.insert deployed { constructorPost.getD deployed default with code := runtime } ∧
      output = .empty := by
  unfold Lambda at succeeded
  simp only at succeeded
  split at succeeded <;> rename_i ran
  · cases congrArg (fun result => result.2.2.2.2.1) succeeded
  · cases congrArg (fun result => result.2.2.2.2.1) succeeded
  · simp only [Prod.mk.injEq] at succeeded
    obtain ⟨address, stored, _, _, status, data⟩ := succeeded
    rw [address] at ran stored status
    have noAccount : accounts.getD deployed default = default := by
      simp [Std.ExtTreeMap.getD_eq_getD_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?, fresh]
    have noCollision : ((default : Account).nonce ≠ (⟨0⟩ : UInt256) ||
        (default : Account).code.size ≠ 0 || (default : Account).storage != default) = false := by decide
    have noDebit : creatorAccount.balance - (⟨0⟩ : UInt256) = creatorAccount.balance :=
      UInt256_subzero _
    have unchanged : accounts.insert creator creatorAccount = accounts := by
      apply Std.ExtTreeMap.ext_getElem?
      intro queried
      by_cases same : creator = queried
      · subst queried
        simp [← Std.ExtTreeMap.get?_eq_getElem?, registered]
      · have different : compare creator queried ≠ .eq :=
          fun h => same (Std.LawfulEqCmp.eq_of_compare h)
        simp [Std.ExtTreeMap.getElem?_insert, different]
    rw [noAccount] at ran
    simp only [noCollision, Bool.false_eq_true, if_false, registered, noDebit] at ran
    rw [unchanged] at ran
    rw [Bool.not_eq_true'] at status
    rw [status, if_neg Bool.false_ne_true] at stored
    exact ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, ran, stored.symm, data.symm⟩

/-- Specialize fresh creation to a constructor that returns the runtime without
mutating the allocation or foreign accounts. Applies to CREATE and CREATE2. -/
theorem lambda_zero_value_fresh_installs_code {fork : Fork}
    {accounts original final : AccountMap} {substate finalSubstate : Substate}
    {creator origin deployed : AccountAddress} {creatorAccount : Account}
    {gas gasLeft price : UInt256} {initcode runtime output : ByteArray} {depth : Fin 1025}
    {salt : Option ByteArray} {header : BlockHeader} {blobs : List ByteArray}
    {blocks : ProcessedBlocks} {writable : Bool}
    (registered : accounts.get? creator = some creatorAccount) (fresh : accounts.get? deployed = none)
    (succeeded : Lambda fork accounts original substate creator origin gas price ⟨0⟩
      initcode depth salt header blobs blocks writable =
        (deployed, final, gasLeft, finalSubstate, true, output))
    (constructor : ∀ {incoming after : AccountMap} {initial accrued : Substate}
      {env : ExecutionEnv} {left : UInt256} {bytes : ByteArray},
      env.code = initcode → env.weiValue = ⟨0⟩ →
      Ξ fork incoming original gas initial env = .ok (.success (after, left, accrued) bytes) →
      after = incoming ∧ bytes = runtime) :
    final = accounts.insert deployed { (default : Account) with nonce := ⟨1⟩, code := runtime } ∧
      output = .empty := by
  obtain ⟨_, _, _, _, _, _, code, value, _, _, _, _, ran, installed, empty⟩ :=
    lambda_zero_value_fresh_success registered fresh succeeded
  obtain ⟨framed, result⟩ := constructor code value ran
  refine ⟨installed.trans ?_, empty⟩
  rw [framed, result, Std.ExtTreeMap.getD_insert_self]
  apply Std.ExtTreeMap.ext_getElem?
  intro addr
  simp +contextual [Std.ExtTreeMap.getElem?_insert]

/-- The destination from the stock CREATE2 preimage. Its salt branch of
`Lambda.L_A` does not use the creator's current nonce. -/
def create2Destination (creator : AccountAddress) (salt initcode : ByteArray) : AccountAddress :=
  Fin.ofNat _ (fromByteArrayBigEndian ((KEC (Lambda.L_A creator ⟨0⟩ (some salt) initcode)).extract 12 32))

theorem lambda_create2_destination {fork : Fork}
    (accounts original : AccountMap) (substate : Substate) (creator origin : AccountAddress)
    (gas price value : UInt256) (initcode : ByteArray) (depth : Fin 1025)
    (salt : ByteArray) (header : BlockHeader) (blobs : List ByteArray)
    (blocks : ProcessedBlocks) (writable : Bool) :
    (Lambda fork accounts original substate creator origin gas price value
      initcode depth (some salt) header blobs blocks writable).1 = create2Destination creator salt initcode := by
  unfold Lambda
  simp only
  split <;> rfl

private theorem xi_invalid_initcode {fork : Fork} {accounts original : AccountMap}
    {substate : Substate} {gas : UInt256} {env : ExecutionEnv}
    (invalid : env.code = ⟨#[0xfe]⟩) :
    Ξ fork accounts original gas substate env = .error .InvalidInstruction := by
  let state := initState accounts original (.ofUInt256 gas) substate env
  have opcode : decode state.executionEnv.code state.machineState.pc = some (.INVALID, .none) := by
    change decode env.code ⟨0⟩ = _
    rw [invalid]
    native_decide
  exact Xi_error_of_X (Xstep_X_X_except gas.toNat state (D_J env.code 0) .InvalidInstruction
    (step_invalid (fork := fork) state opcode))

/-- An occupied CREATE2 destination runs the actual collision replacement byte
`INVALID`; creation consumes its child's gas, returns empty bytes, and keeps
the account map supplied to `Lambda` (after the caller's nonce increment). -/
theorem lambda_create2_collision {fork : Fork}
    {accounts original : AccountMap} {substate : Substate} {creator origin : AccountAddress}
    {gas price value : UInt256} {initcode salt : ByteArray} {depth : Fin 1025}
    {header : BlockHeader} {blobs : List ByteArray} {blocks : ProcessedBlocks} {writable : Bool}
    (occupied : let existing := accounts.getD (create2Destination creator salt initcode) default
      (existing.nonce ≠ ⟨0⟩ || existing.code.size ≠ 0 || existing.storage != default) = true) :
    ∃ accrued, Lambda fork accounts original substate creator origin gas price value
      initcode depth (some salt) header blobs blocks writable =
        (create2Destination creator salt initcode, accounts, ⟨0⟩, accrued, false, .empty) := by
  have address (nonce : UInt256) :
      (Fin.ofNat AccountAddress.size (fromByteArrayBigEndian
        ((KEC (Lambda.L_A creator nonce (some salt) initcode)).extract 12 32)) : AccountAddress) =
        create2Destination creator salt initcode := rfl
  unfold Lambda
  simp only [address, occupied, if_true]
  rw [xi_invalid_initcode rfl]
  exact ⟨_, rfl⟩

end Ethereum.EVM
