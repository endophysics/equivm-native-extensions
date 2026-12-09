import EVM.Semantics

namespace Ethereum.EVM

/-- A failed message restores the entry account map and accrued substate. The
caller still receives the gas and return data produced by the failure. -/
theorem theta_failure_rolls_back {fork : Fork}
    {accounts original final : AccountMap} {substate finalSubstate : Substate}
    {sender origin target : AccountAddress} {code : ToExecute}
    {gas gasLeft price value contextValue : UInt256} {input output : ByteArray}
    {depth : Fin 1025} {header : BlockHeader} {blobs : List ByteArray}
    {blocks : ProcessedBlocks} {writable : Bool}
    (failed : Θ fork accounts original substate sender origin target code gas price
      value contextValue input depth header blobs blocks writable =
        (final, gasLeft, finalSubstate, false, output)) :
    final = accounts ∧ finalSubstate = substate := by
  unfold Θ at failed
  simp at failed
  obtain ⟨stored, _, accrued, rolledBack, _⟩ := failed
  exact ⟨(by simpa only [rolledBack, if_true] using stored.symm),
    (by simpa only [rolledBack, if_true] using accrued.symm)⟩

end Ethereum.EVM
