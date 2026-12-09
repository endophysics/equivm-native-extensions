import Reasoning.OperationalPrefix
import EquiVMNative.OperationalCalls
import Reasoning.Memory

/-!
A child receipt needs a real path from the invoking bytecode frame's entry.
Use the pinned `XstepN` prefix view and the exact native CALL/DELEGATECALL
projection, not the terminal-result relation `RD`. Selection only probes the
opcode, stack operands and four bytes of memory; the resulting certificate
refers to the actual child request and can describe a reverting parent.
-/

namespace EquiVMNative

open Ethereum Ethereum.EVM Reasoning.OperationalPrefix Reasoning.Reach

structure NativeCallPoint where
  code : ByteArray
  steps : Nat
  cursor : State
  child : OperationalCall

/-- Public delegate evidence for the same observation returned by selection. -/
def NativeCallPoint.Delegated (point : NativeCallPoint) (parent : OperationalCallRequest) : Prop :=
  let start := parent.codeEntry point.code
  ∃ (a : DelegateCall) (tail : List UInt256),
    a.Occurred .cancun point.code start.executionEnv start.machineState.gasAvailable start point.cursor
      point.child.next (Cursor.ofState point.cursor) point.steps
      (parent.gas.toNat - point.cursor.machineState.gasAvailable.toNat) tail point.child.reply

/-- The selected instruction consumes remaining parent fuel, and its actual
native transition uses the extracted child's exact request. `reply` may fail;
its parent's ability to commit is a separate statement. -/
structure NativeCallPoint.Occurs (point : NativeCallPoint) (parent : OperationalCallRequest) : Prop where
  executable : parent.executable = .Code point.code
  fuel : point.steps < parent.gas.toNat + 1
  reached : Reached .cancun (D_J point.code 0) point.steps (parent.gas.toNat + 1) (parent.codeEntry point.code)
    (parent.gas.toNat + 1 - point.steps) point.cursor
  observed : observeCall .cancun point.cursor = some point.child
  reply : point.child.reply = point.child.request.reply .cancun
  transition : if point.child.opcode = .DELEGATECALL then point.Delegated parent
    else Xstep .cancun (D_J point.code 0) point.cursor = .ok (point.child.next, none)

/-- Attach the observed native transition to the prefix that reached it. -/
theorem NativeCallPoint.occurs_of_observed {point : NativeCallPoint} {parent : OperationalCallRequest}
    (installed : parent.executable = .Code point.code)
    (path : Reached .cancun (D_J point.code 0) point.steps (parent.gas.toNat + 1)
      (parent.codeEntry point.code) (parent.gas.toNat + 1 - point.steps) point.cursor)
    (observed : observeCall .cancun point.cursor = some point.child) :
    point.Occurs parent := by
  have spent := path.gas
  change point.cursor.machineState.gasAvailable.toNat + point.steps ≤ parent.gas.toNat at spent
  obtain ⟨reply, successor⟩ := observeCall_sound observed
  refine ⟨installed, by omega, path, observed, reply, ?_⟩
  by_cases opcode : point.child.opcode = .DELEGATECALL
  · rw [if_pos opcode]
    exact observeCall_delegate_occurs path rfl opcode observed
  · rw [if_neg opcode]
    have codeAt := congrArg ExecutionEnv.code path.environment
    change point.code = point.cursor.executionEnv.code at codeAt
    exact codeAt.symm ▸ successor

theorem NativeCallPoint.Occurs.delegate {point parent} (occurs : NativeCallPoint.Occurs point parent)
    (opcode : point.child.opcode = .DELEGATECALL) : point.Delegated parent := by
  simpa only [if_pos opcode] using occurs.transition

theorem NativeCallPoint.Occurs.successor {point parent} (occurs : NativeCallPoint.Occurs point parent) :
    Xstep .cancun (D_J point.code 0) point.cursor = .ok (point.child.next, none) := by
  by_cases opcode : point.child.opcode = .DELEGATECALL
  · obtain ⟨_, _, h⟩ := occurs.delegate opcode
    exact h.localStep.step
  · simpa only [if_neg opcode] using occurs.transition

/-- The observed successor, not a cursor chosen by continuation equality,
is the next state on the same entry prefix. -/
theorem NativeCallPoint.Occurs.nextReached {point parent} (occurs : NativeCallPoint.Occurs point parent) :
    Reached .cancun (D_J point.code 0) (point.steps + 1) (parent.gas.toNat + 1)
      (parent.codeEntry point.code) (parent.gas.toNat + 1 - (point.steps + 1)) point.child.next := by
  by_cases opcode : point.child.opcode = .DELEGATECALL
  · obtain ⟨_, _, h⟩ := occurs.delegate opcode
    exact h.nextReached
  · have room : 0 < parent.gas.toNat + 1 - point.steps := by have := occurs.fuel; omega
    have step : Xstep .cancun (D_J point.code 0) point.cursor = .ok (point.child.next, none) := by
      simpa only [if_neg opcode] using occurs.transition
    simpa only [Nat.sub_sub] using occurs.reached.advance room step

/-- The native continuation's exact projections, whether or not the child
succeeded. Occurrence also supplies the prefix and executable identity. -/
theorem NativeCallPoint.Occurs.successorResult {point parent} (occurs : NativeCallPoint.Occurs point parent) :
    point.child.Successor point.cursor :=
  observeCall_successor occurs.observed

theorem NativeCallPoint.Occurs.nextEnvironment {point parent} (occurs : NativeCallPoint.Occurs point parent) :
    point.child.next.executionEnv = parent.codeEnv point.code :=
  occurs.successorResult.environment.trans occurs.reached.environment.symm

/-- The observed call and the actual reached prefix both preserve the
original transaction map. -/
theorem NativeCallPoint.Occurs.nextOriginal {point parent} (occurs : NativeCallPoint.Occurs point parent) :
    point.child.next.σ₀ = parent.original :=
  occurs.successorResult.original.trans occurs.reached.original

structure NativeCallSelection where
  opcode : Operation
  target : Option AccountAddress := none
  selector : Option UInt256 := none

/-- Four-byte ABI selector, interpreted as an unshifted big-endian word. -/
def nativeAbiSelector (input : ByteArray) : UInt256 :=
  uInt256OfByteArray (input.readWithPadding 0 4)

private theorem paddedRead_size (memory : ByteArray) (offset size : Nat) :
    (memory.readWithPadding offset size).size = size := by
  rw [ByteArray.readWithPadding, ByteArray.size_append, ByteArray_zeroes_size,
    Reasoning.Theory.readWithoutPadding_eq_extract_total, ByteArray.size_extract]
  omega

private theorem paddedRead_prefix (memory : ByteArray) (offset size : Nat) (long : 4 ≤ size) :
    (memory.readWithPadding offset size).readWithPadding 0 4 =
      memory.readWithPadding offset 4 := by
  rw [Reasoning.Theory.readWithPadding_eq_extract_unbounded _ _ _ (by decide)
    (by simpa only [Nat.zero_add, paddedRead_size])]
  simp only [Nat.zero_add, ByteArray.readWithPadding,
    Reasoning.Theory.readWithoutPadding_eq_extract_total]
  set available := (memory.extract offset (offset + size)).size with hAvailable
  have sizeAvailable : available = min (offset + size) memory.size - offset := by
    rw [hAvailable, ByteArray.size_extract]
  by_cases fits : 4 ≤ available
  · rw [Reasoning.Theory.extract_append_left _ _ _ _ fits,
      Reasoning.Theory.extract_extract_BA, Nat.add_zero,
      Nat.min_eq_left (show offset + 4 ≤ offset + size by omega)]
    rw [ByteArray.size_extract, show min (offset + 4) memory.size - offset = 4 by omega]
    rw [Reasoning.Theory.zeroes_zero (by decide : 4 - 4 = 0)]
    apply ByteArray.ext
    rw [ByteArray.data_append]
    exact Array.append_empty.symm
  · have ends : memory.size < offset + 4 := by omega
    have same : memory.extract offset (offset + size) = memory.extract offset (offset + 4) := by
      apply ByteArray.ext
      simp only [ByteArray.data_extract]
      exact (Array.extract_eq_of_size_le_stop (by change memory.size ≤ offset + size; omega)).trans
        (Array.extract_eq_of_size_le_stop (by change memory.size ≤ offset + 4; omega)).symm
    have padding : (ByteArray.zeroes (size - available)).extract 0 (4 - available) =
        ByteArray.zeroes (4 - available) := by
      apply ByteArray.ext
      apply Array.toList_inj.mp
      simp only [ByteArray.data_extract, Array.toList_extract, Reasoning.Theory.byteArray_zeroes_toList,
        List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero, List.take_replicate,
        Nat.min_eq_left (by omega : 4 - available ≤ size - available)]
    rw [← same, ← hAvailable, Reasoning.Theory.extract_append_span _ _ _ _ (by omega) (by omega),
      ← hAvailable, Reasoning.Theory.byteArray_extract_self, padding]

private def NativeCallSelection.acceptsInput (choice : NativeCallSelection) (memory : ByteArray)
    (target offset size : UInt256) : Bool :=
  choice.target.all (· == AccountAddress.ofUInt256 target) &&
    choice.selector.all (fun selector => 4 ≤ size.toNat &&
      uInt256OfByteArray (memory.readWithPadding offset.toNat 4) == selector)

private def NativeCallSelection.accepts (choice : NativeCallSelection) (state : State) : Bool :=
  let machine := state.machineState
  let selected := choice.acceptsInput machine.memory
  decide (decode state.executionEnv.code machine.pc = some (choice.opcode, none)) &&
    match choice.opcode, machine.stack with
    | .CALL, _ :: target :: value :: offset :: size :: _ => value == ⟨0⟩ && selected target offset size
    | .DELEGATECALL, _ :: target :: offset :: size :: _ => selected target offset size
    | _, _ => false

/-- A reached child that actually has the requested opcode, optional target
and optional ABI selector. The payload is the native child request's input. -/
structure NativeCallPoint.Selected (point : NativeCallPoint) (parent : OperationalCallRequest)
    (choice : NativeCallSelection) : Prop where
  occurs : point.Occurs parent
  opcode : point.child.opcode = choice.opcode
  target : ∀ {target}, choice.target = some target → point.child.request.target = target
  selector : ∀ {selector}, choice.selector = some selector → nativeAbiSelector point.child.request.input = selector
  selectorLength : choice.selector.isSome = true → 4 ≤ point.child.request.input.size

theorem NativeCallPoint.Selected.context {point parent choice} (selected : NativeCallPoint.Selected point parent choice) :
    point.child.Context point.cursor :=
  observeCall_context selected.occurs.observed

/-- The child source and storage owner relative to the reached parent frame.
DELEGATECALL inherits both; CALL uses the parent's owner as its source and
the child's target as its storage owner. -/
theorem NativeCallPoint.Selected.parentContext {point parent choice}
    (selected : NativeCallPoint.Selected point parent choice) :
    point.child.request.source = (if choice.opcode = .DELEGATECALL then parent.source else parent.owner) ∧
      point.child.request.owner = (if choice.opcode = .DELEGATECALL then parent.owner else point.child.request.target) := by
  have source := selected.context.source
  have owner := selected.context.owner
  rw [selected.opcode, ← selected.occurs.reached.environment] at source owner
  refine ⟨?_, owner⟩
  by_cases delegate : choice.opcode = .DELEGATECALL
  · rw [if_pos delegate] at source ⊢
    exact source.trans (AccountAddress.ofUInt256_ofNat parent.source)
  · simpa only [if_neg delegate] using source

/-- Zero value transfer does not erase the apparent value inherited by DELEGATECALL. -/
theorem NativeCallPoint.Selected.parentContextValue {point parent choice}
    (selected : NativeCallPoint.Selected point parent choice) :
    point.child.request.contextValue = (if choice.opcode = .DELEGATECALL then parent.contextValue else ⟨0⟩) := by
  have value := selected.context.contextValue
  rw [selected.opcode, ← selected.occurs.reached.environment] at value
  exact value

private theorem selected_of_accepts {point parent choice} (occurs : NativeCallPoint.Occurs point parent)
    (picked : choice.accepts point.cursor = true) : point.Selected parent choice := by
  have native := observeCall_context occurs.observed
  simp only [NativeCallSelection.accepts, Bool.and_eq_true, decide_eq_true_eq] at picked
  obtain ⟨decoded, picked⟩ := picked
  have opcode : point.child.opcode = choice.opcode :=
    congrArg Prod.fst (Option.some.inj (native.instruction.symm.trans decoded))
  obtain ⟨target, offset, size, operands, targetAt, inputAt⟩ := native.operands
  have args : choice.acceptsInput point.cursor.machineState.memory target offset size = true := by
    rcases operands with ⟨call, gas, out, outSize, rest, stack⟩ | ⟨delegate, gas, out, outSize, rest, stack⟩
    · have choiceCall : choice.opcode = .CALL := opcode.symm.trans call
      rw [choiceCall, stack] at picked
      simpa only [beq_self_eq_true, Bool.true_and] using picked
    · have choiceDelegate : choice.opcode = .DELEGATECALL := opcode.symm.trans delegate
      rw [choiceDelegate, stack] at picked
      exact picked
  simp only [NativeCallSelection.acceptsInput, Bool.and_eq_true] at args
  obtain ⟨targetChecked, selectorChecked⟩ := args
  refine ⟨occurs, opcode, ?_, ?_, ?_⟩
  · intro target chosen
    rw [chosen] at targetChecked
    exact targetAt.trans (eq_of_beq targetChecked).symm
  · intro selector chosen
    simp only [chosen, Option.all_some, Bool.and_eq_true, decide_eq_true_eq] at selectorChecked
    obtain ⟨long, selected⟩ := selectorChecked
    rw [inputAt, nativeAbiSelector, paddedRead_prefix _ _ _ long]
    exact eq_of_beq selected
  · cases h : choice.selector with
    | none => simp
    | some selector =>
      intro _
      simp only [h, Option.all_some, Bool.and_eq_true, decide_eq_true_eq] at selectorChecked
      rw [inputAt, paddedRead_size]
      exact selectorChecked.1

/-- Probe a bounded native frame for a selected zero-value CALL or delegate.
This search never uses a supplied cursor, gas estimate, or resulting map. -/
def findNativeCall (parent : OperationalCallRequest) (choice : NativeCallSelection) (limit : Nat) : Option NativeCallPoint := do
  let .Code code := parent.executable | none
  let (steps, cursor) ← findBeforeHalt .cancun (D_J code 0) choice.accepts limit
    (parent.gas.toNat + 1) (parent.codeEntry code)
  let child ← observeCall .cancun cursor
  pure ⟨code, steps, cursor, child⟩

theorem find_native_call_selected {parent choice limit point} (found : findNativeCall parent choice limit = some point) :
    point.Selected parent choice := by
  unfold findNativeCall at found
  cases executable : parent.executable with
  | Precompiled _ => simp [executable] at found
  | Code code =>
    rw [executable] at found
    cases picked : findBeforeHalt .cancun (D_J code 0) choice.accepts limit
        (parent.gas.toNat + 1) (parent.codeEntry code) with
    | none => simp [picked] at found
    | some location =>
      obtain ⟨steps, cursor⟩ := location
      cases observed : observeCall .cancun cursor with
      | none => simp [picked, observed] at found
      | some child =>
        simp [picked, observed] at found
        subst point
        obtain ⟨_, accepted, reached⟩ := findBeforeHalt_sound picked
        exact selected_of_accepts (NativeCallPoint.occurs_of_observed executable reached observed) accepted

theorem find_native_call_occurs {parent choice limit point} (found : findNativeCall parent choice limit = some point) :
    point.Occurs parent :=
  (find_native_call_selected found).occurs

end EquiVMNative
