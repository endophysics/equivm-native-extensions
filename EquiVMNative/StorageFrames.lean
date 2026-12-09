import Reasoning.Storage
import Reasoning.TransientStorage

namespace Reasoning.Theory

open Ethereum Ethereum.EVM

/-- The persistent-word projection of a static call's stock state frame. -/
theorem accountStaticStateEq_storage_getD {before after : AccountMap}
    (frame : accountStaticStateEq before after) (owner : AccountAddress) (slot fallback : UInt256) :
    ((before.get? owner).option fallback (fun acc => acc.storage.getD slot fallback)) =
      ((after.get? owner).option fallback (fun acc => acc.storage.getD slot fallback)) :=
  accountStorageStateEq_storage_getD (fun addr => ⟨(frame addr).1, (frame addr).2.1⟩) owner slot fallback

/-- `TSTORE` changes no account except its transient storage owner. -/
theorem tstoreAccountMap_get?_ne (accounts : AccountMap) (read owner : AccountAddress)
    (slot value : UInt256) (distinct : read ≠ owner) :
    (tstoreAccountMap owner accounts slot value).get? read = accounts.get? read := by
  unfold tstoreAccountMap
  cases accounts.get? owner with
  | none => rfl
  | some _ => exact accountMap_get?_insert_ne _ _ _ _ distinct

/-- In Cancun, persistent writes leave code resolution unchanged at every
address, including the code and storage owners of an installed proxy. -/
theorem sstoreAccountMap_toExecute_cancun (accounts : AccountMap) (owner target : AccountAddress)
    (slot value : UInt256) :
    toExecute .cancun (sstoreAccountMap owner accounts slot value) target = toExecute .cancun accounts target := by
  unfold toExecute
  by_cases precompiled : target ∈ π .cancun
  · simp only [precompiled, if_true]
  simp only [precompiled, if_false]
  by_cases same : target = owner
  · subst target
    unfold sstoreAccountMap
    cases found : accounts.get? owner with
    | none => simpa only [Option.option, found]
    | some account =>
      simp only [Option.option, Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_insert_self]
      split <;> rfl
  · rw [sstoreAccountMap_get?_ne accounts target owner slot value same]
    cases accounts.get? target <;> rfl

end Reasoning.Theory
