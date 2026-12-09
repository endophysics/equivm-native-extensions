import EquiVMNative.CallOccurrence

namespace EquiVMNative.SelectedCallRegression

open Ethereum Ethereum.EVM

private def parent (size : UInt8) (last : UInt8) : OperationalCallRequest :=
  { accounts := ∅, original := ∅, substate := default
    target := 0x41, owner := 0x41
    -- MSTORE the selector as the low four bytes; CALL from offset 28.
    executable := .Code ⟨#[0x63, 0x23, 0xb8, 0x72, last, 0x5f, 0x52, 0x5f, 0x5f,
      0x60, size, 0x60, 28, 0x5f, 0x60, 0x42, 0x60, 0xff, 0xf1, 0x00]⟩
    source := 0x40, origin := 0x40, gas := ⟨100000⟩, gasPrice := ⟨0⟩
    contextValue := ⟨0⟩, input := .empty, depth := 0, header := default
    blobs := [], blocks := default, writable := true }

private def transferFrom : NativeCallSelection := ⟨.CALL, some 0x42, some ⟨0x23b872dd⟩⟩
private def wrongTarget : NativeCallSelection := ⟨.CALL, some 0x43, some ⟨0x23b872dd⟩⟩
private def wrongSelector : NativeCallSelection := ⟨.CALL, some 0x42, some ⟨0x23b872de⟩⟩

/-- The actual reached child may be certified as the selected `transferFrom`,
but not as a call to another address or to another ABI selector. -/
theorem wrongIdentityExcluded :
    ∃ point : NativeCallPoint, point.Selected (parent 100 0xdd) transferFrom ∧
      ¬ point.Selected (parent 100 0xdd) wrongTarget ∧
      ¬ point.Selected (parent 100 0xdd) wrongSelector := by
  have found : (findNativeCall (parent 100 0xdd) transferFrom 16).isSome = true := by native_decide
  obtain ⟨point, found⟩ := Option.isSome_iff_exists.mp found
  have actual := find_native_call_selected found
  refine ⟨point, actual, ?_, ?_⟩
  · intro unrelated
    have different : (0x42 : AccountAddress) ≠ 0x43 := by decide
    exact different ((actual.target rfl).symm.trans (unrelated.target rfl))
  · intro unrelated
    have different : (⟨0x23b872dd⟩ : UInt256) ≠ ⟨0x23b872de⟩ := by decide
    exact different ((actual.selector rfl).symm.trans (unrelated.selector rfl))

/-- A padded prefix cannot turn three actual input bytes into an ABI selector. -/
theorem shortInputExcluded :
    (findNativeCall (parent 3 0) ⟨.CALL, some 0x42, none⟩ 16).isSome = true ∧
      (findNativeCall (parent 3 0) ⟨.CALL, some 0x42, some ⟨0x23b87200⟩⟩ 16).isNone = true := by
  constructor <;> native_decide

private def delegateParent : OperationalCallRequest :=
  { parent 4 0xdd with
    accounts := (∅ : AccountMap).insert 0x41 default |>.insert 0x42
      { (default : Account) with code := ⟨#[0x34, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3]⟩ }
    -- Leave a sentinel below the six DELEGATECALL operands.
    executable := .Code ⟨#[0x60, 0xa5, 0x5f, 0x5f, 0x5f, 0x5f, 0x60, 0x42, 0x61, 0xff, 0xff, 0xf4, 0x00]⟩
    contextValue := ⟨7⟩ }

/-- DELEGATECALL runs different code in the parent's storage and apparent
value context. Its child actually returns CALLVALUE, and its success word
replaces exactly six operands, not the low sentinel. -/
theorem delegateInheritsContext :
    ∃ point : NativeCallPoint, point.Selected delegateParent ⟨.DELEGATECALL, some 0x42, none⟩ ∧
      Reasoning.OperationalPrefix.Reached .cancun (D_J point.code 0) (point.steps + 1) (delegateParent.gas.toNat + 1)
        (delegateParent.codeEntry point.code) (delegateParent.gas.toNat + 1 - (point.steps + 1)) point.child.next ∧
      point.child.request.owner = 0x41 ∧ point.child.request.source = 0x40 ∧
      point.child.request.contextValue = ⟨7⟩ ∧
      point.child.next.machineState.returnData = (UInt256.ofNat 7).toByteArray ∧
      point.child.next.machineState.stack = [⟨1⟩, ⟨0xa5⟩] := by
  let choice : NativeCallSelection := ⟨.DELEGATECALL, some 0x42, none⟩
  have ran : (findNativeCall delegateParent choice 16).any (fun point => decide
      (point.child.reply.2.2.2.1 = true ∧ point.child.reply.2.2.2.2 = (UInt256.ofNat 7).toByteArray ∧
        point.cursor.machineState.stack.drop 6 = [⟨0xa5⟩])) = true := by native_decide
  cases found : findNativeCall delegateParent choice 16 with
  | none => simp [found] at ran
  | some point =>
    have selected := find_native_call_selected found
    simp only [found, Option.any_some, decide_eq_true_eq] at ran
    obtain ⟨status, wire, tail⟩ := ran
    have opcode : point.child.opcode = .DELEGATECALL := selected.opcode
    obtain ⟨a, rest, occurred⟩ := selected.occurs.delegate opcode
    have frame := occurred.localStep
    have stackTail : rest = [⟨0xa5⟩] := by
      simpa only [frame.operands_eq, Reasoning.Reach.DelegateCall.stack, List.drop_succ_cons,
        List.drop_zero] using tail
    exact ⟨point, selected, occurred.nextReached, selected.parentContext.2, selected.parentContext.1,
      selected.parentContextValue,
      frame.after.returndata_eq.trans wire, by
        simpa only [Reasoning.Reach.DelegateCall.outCursor, status, if_true, stackTail]
          using frame.after.stack_eq⟩

end EquiVMNative.SelectedCallRegression
