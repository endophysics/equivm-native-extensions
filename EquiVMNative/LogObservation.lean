import Reasoning.Reach

open Ethereum Ethereum.EVM

namespace Reasoning.Reach

open Reasoning.Theory

/-- A selected cursor with the same terminal result has a native log step
that appends the specified entry there. Existence of this cursor does not
prove that it occurred or that its log survived in the returned substate. -/
def ContinuationLogStep (fork : Fork) (code : ByteArray) (gas : Sat256) (start : State)
    (pc : UInt256) (entry : LogEntry) : Prop :=
  ∃ (steps : Nat) (before after : State),
    before.machineState.pc = pc ∧
    X fork (gas.toNat + 1) (D_J code 0) start = X fork (gas.toNat + 1 - steps) (D_J code 0) before ∧
    Xstep fork (D_J code 0) before = .ok (after, .none) ∧
    after.substate.logSeries = before.substate.logSeries.push entry

/-- Describe an exact one-topic log on the selected continuation. -/
theorem RD.observeLog1 {fork code env gas start pc mem aw data accounts steps cost}
    {off size topic : UInt256} {tail : List UInt256}
    (reached : RD fork code env gas start pc (off :: size :: topic :: tail)
      mem aw data accounts steps cost)
    (op : decode code pc = some (.LOG1, .none)) (writable : env.perm = true) (room : tail.length ≤ 1024) :
    X fork (gas.toNat + 1) (D_J code 0) start = .error .OutOfGass ∨
    ContinuationLogStep fork code gas start pc ⟨env.codeOwner, #[topic], mem.readWithPadding off.toNat size.toNat⟩ := by
  rcases reached with exhausted | ⟨s, trace, codeAt, pcAt, stackAt, _, stepsFit, costFit, memAt, _, _, _, envAt, _⟩
  · exact Or.inl exhausted
  have step := log1_xstep (fork := fork) codeAt pcAt op (envAt ▸ writable) stackAt room
  split at step
  · have fuel : gas.toNat + 1 - steps = (gas.toNat - steps) + 1 := by omega
    exact Or.inl (trace.trans (by rw [fuel]; exact Xstep_X_X_except _ s _ _ step))
  · exact Or.inr ⟨steps, s, _, pcAt, trace, step, by simp only [stLog1, envAt, memAt]⟩

/-- Describe an exact two-topic log on the selected continuation. -/
theorem RD.observeLog2 {fork code env gas start pc mem aw data accounts steps cost}
    {off size topic₀ topic₁ : UInt256} {tail : List UInt256}
    (reached : RD fork code env gas start pc (off :: size :: topic₀ :: topic₁ :: tail)
      mem aw data accounts steps cost)
    (op : decode code pc = some (.LOG2, .none)) (writable : env.perm = true) (room : tail.length ≤ 1024) :
    X fork (gas.toNat + 1) (D_J code 0) start = .error .OutOfGass ∨
    ContinuationLogStep fork code gas start pc
      ⟨env.codeOwner, #[topic₀, topic₁], mem.readWithPadding off.toNat size.toNat⟩ := by
  rcases reached with exhausted | ⟨s, trace, codeAt, pcAt, stackAt, _, stepsFit, costFit, memAt, _, _, _, envAt, _⟩
  · exact Or.inl exhausted
  have step := log2_xstep (fork := fork) codeAt pcAt op (envAt ▸ writable) stackAt room
  split at step
  · have fuel : gas.toNat + 1 - steps = (gas.toNat - steps) + 1 := by omega
    exact Or.inl (trace.trans (by rw [fuel]; exact Xstep_X_X_except _ s _ _ step))
  · exact Or.inr ⟨steps, s, _, pcAt, trace, step, by simp only [stLog2, envAt, memAt]⟩

/-- `genLog3` advances the selected cursor, omitting substate. Recover the
log shape from that cursor's native step. -/
theorem RD.observeLog3 {fork code env gas start pc mem aw data accounts steps cost}
    {off size topic₀ topic₁ topic₂ : UInt256} {tail : List UInt256}
    (reached : RD fork code env gas start pc (off :: size :: topic₀ :: topic₁ :: topic₂ :: tail)
      mem aw data accounts steps cost)
    (op : decode code pc = some (.LOG3, .none)) (writable : env.perm = true) (room : tail.length ≤ 1024) :
    X fork (gas.toNat + 1) (D_J code 0) start = .error .OutOfGass ∨
    ContinuationLogStep fork code gas start pc
      ⟨env.codeOwner, #[topic₀, topic₁, topic₂], mem.readWithPadding off.toNat size.toNat⟩ := by
  rcases reached with exhausted | ⟨s, trace, codeAt, pcAt, stackAt, _, stepsFit, costFit, memAt, _, _, _, envAt, _⟩
  · exact Or.inl exhausted
  have step := log3_xstep (fork := fork) codeAt pcAt op (envAt ▸ writable) stackAt room
  split at step
  · have fuel : gas.toNat + 1 - steps = (gas.toNat - steps) + 1 := by omega
    exact Or.inl (trace.trans (by rw [fuel]; exact Xstep_X_X_except _ s _ _ step))
  · exact Or.inr ⟨steps, s, _, pcAt, trace, step, by simp only [stLog3, envAt, memAt]⟩

/-- `genLog4` advances the selected cursor, omitting substate. Recover the
log shape from that cursor's native step. -/
theorem RD.observeLog4 {fork code env gas start pc mem aw data accounts steps cost}
    {off size topic₀ topic₁ topic₂ topic₃ : UInt256} {tail : List UInt256}
    (reached : RD fork code env gas start pc (off :: size :: topic₀ :: topic₁ :: topic₂ :: topic₃ :: tail)
      mem aw data accounts steps cost)
    (op : decode code pc = some (.LOG4, .none)) (writable : env.perm = true) (room : tail.length ≤ 1024) :
    X fork (gas.toNat + 1) (D_J code 0) start = .error .OutOfGass ∨
    ContinuationLogStep fork code gas start pc
      ⟨env.codeOwner, #[topic₀, topic₁, topic₂, topic₃], mem.readWithPadding off.toNat size.toNat⟩ := by
  rcases reached with exhausted | ⟨s, trace, codeAt, pcAt, stackAt, _, stepsFit, costFit, memAt, _, _, _, envAt, _⟩
  · exact Or.inl exhausted
  have step := log4_xstep (fork := fork) codeAt pcAt op (envAt ▸ writable) stackAt room
  split at step
  · have fuel : gas.toNat + 1 - steps = (gas.toNat - steps) + 1 := by omega
    exact Or.inl (trace.trans (by rw [fuel]; exact Xstep_X_X_except _ s _ _ step))
  · exact Or.inr ⟨steps, s, _, pcAt, trace, step, by simp only [stLog4, envAt, memAt]⟩

end Reasoning.Reach
