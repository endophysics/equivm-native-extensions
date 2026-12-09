import EquiVMNative.CallOccurrence
import EquiVMNative.ExactState

namespace EquiVMNative

open Ethereum Ethereum.EVM Reasoning.OperationalPrefix

abbrev NativeCallPoint.suffixFuel (point : NativeCallPoint) (parent : OperationalCallRequest) : Nat :=
  parent.gas.toNat - point.steps

abbrev NativeCallPoint.suffix (point : NativeCallPoint) (parent : OperationalCallRequest) :=
  X .cancun (point.suffixFuel parent) (D_J point.code 0) point.child.next

/-- The suffix actually starts at the ordinary successor of this reached call. -/
theorem NativeCallPoint.Occurs.continuation {point : NativeCallPoint} {parent : OperationalCallRequest}
    (occurs : point.Occurs parent) :
    X .cancun (parent.gas.toNat + 1) (D_J point.code 0) (parent.codeEntry point.code) = point.suffix parent := by
  have fuel : parent.gas.toNat + 1 - (point.steps + 1) = point.suffixFuel parent := by
    unfold NativeCallPoint.suffixFuel
    omega
  simpa only [NativeCallPoint.suffix, fuel] using occurs.nextReached.continuation

/-- The selected forwarder returns the actual child's map, substate and bytes.
This permits a local decoding/return suffix, not catching a failed child and
returning success, or overwriting its effects. -/
structure NativeCallPoint.Forwards (point : NativeCallPoint) (parent : OperationalCallRequest) : Prop where
  occurs : point.Occurs parent
  status : point.child.reply.2.2.2.1 = true
  suffix : ∃ last,
    point.suffix parent = .ok (.success last point.child.reply.2.2.2.2) ∧
      last.accountMap = point.child.reply.1 ∧ last.substate = point.child.reply.2.2.1 ∧
      last.accountMap.isEmpty = false

/-- Only gas is separately charged by the parent. Its reply contains the
child's committed map, substate and unmodified bytes. -/
theorem NativeCallPoint.Forwards.reply {point : NativeCallPoint} {parent : OperationalCallRequest}
    (forward : point.Forwards parent) :
    ∃ left, parent.reply .cancun = (point.child.reply.1, left, point.child.reply.2.2.1,
      true, point.child.reply.2.2.2.2) := by
  obtain ⟨last, ran, map, accrued, present⟩ := forward.suffix
  refine ⟨last.machineState.gasAvailable.toUInt256, ?_⟩
  rw [parent.reply_code forward.occurs.executable, forward.occurs.continuation, ran]
  simp only [← map, ← accrued, present, Bool.false_eq_true, if_false]

/-- A reverting suffix rolls the parent back to its entry map and substate,
including any changes from earlier successful children. -/
theorem NativeCallPoint.Occurs.rejected {point : NativeCallPoint} {parent : OperationalCallRequest}
    (occurs : point.Occurs parent) {left : UInt256} {bytes : ByteArray}
    (failed : point.suffix parent = .ok (.revert left bytes)) :
    parent.reply .cancun = (parent.accounts, left, parent.substate, false, bytes) := by
  rw [parent.reply_code occurs.executable, occurs.continuation, failed]

/-- Executable admission of the suffix of one reached call. Compare full
native maps (including transient storage) and accrued substates, not
persistent snapshots or an ABI-width test. -/
def NativeCallPoint.forwardCheck (point : NativeCallPoint) (parent : OperationalCallRequest) : Bool :=
  match point.suffix parent with
  | .ok (.success last bytes) =>
    point.child.reply.2.2.2.1 &&
      decide (bytes = point.child.reply.2.2.2.2) &&
      nativeAccountMapCheck last.accountMap point.child.reply.1 &&
      nativeSubstateCheck last.substate point.child.reply.2.2.1 &&
      !last.accountMap.isEmpty
  | _ => false

theorem NativeCallPoint.forwards_of_check {point : NativeCallPoint} {parent : OperationalCallRequest}
    (occurs : point.Occurs parent) (checked : point.forwardCheck parent = true) :
    point.Forwards parent := by
  unfold NativeCallPoint.forwardCheck at checked
  split at checked
  next result bytes ran =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at checked
    obtain ⟨⟨⟨⟨status, wire⟩, map⟩, accrued⟩, live⟩ := checked
    exact ⟨occurs, status, result, wire ▸ ran, native_account_map_check_sound map,
      native_substate_check_sound accrued, live⟩
  next => contradiction

end EquiVMNative
