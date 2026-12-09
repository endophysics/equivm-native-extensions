import EquiVMNative.StorageFrames

namespace EquiVMNative

open Ethereum Ethereum.EVM Reasoning.Reach Reasoning.Theory

theorem toExecute_cancun_getD (accounts : AccountMap) (target : AccountAddress) :
    toExecute .cancun accounts target =
      if target ∈ π .cancun then .Precompiled target else .Code (accounts.getD target default).code := by
  unfold toExecute
  rw [Std.ExtTreeMap.getD_eq_getD_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?]
  split
  · rfl
  · cases accounts.get? target <;> rfl

/-- Transient storage changes neither proxy nor implementation resolution. -/
theorem tstoreAccountMap_toExecute_cancun (accounts : AccountMap) (owner target : AccountAddress)
    (slot value : UInt256) :
    toExecute .cancun (tstoreAccountMap owner accounts slot value) target = toExecute .cancun accounts target := by
  simp only [toExecute_cancun_getD, Std.ExtTreeMap.getD_eq_getD_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?]
  by_cases same : target = owner
  · subst target
    unfold tstoreAccountMap
    cases found : accounts.get? owner with
    | none => simp only [Option.option, found]
    | some account =>
      by_cases zero : (value == default) = true <;>
        simp only [Option.option, Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_insert_self,
          zero, if_true] <;> rfl
  · rw [tstoreAccountMap_get?_ne accounts target owner slot value same]

/-- Static execution preserves Cancun code resolution, including the native
precompile addresses. -/
theorem accountStaticStateEq_toExecute_cancun {before after : AccountMap} (frame : accountStaticStateEq before after)
    (owner : AccountAddress) : toExecute .cancun before owner = toExecute .cancun after owner := by
  simp only [toExecute_cancun_getD, (frame owner).2.2]

end EquiVMNative
