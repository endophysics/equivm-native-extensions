import Reasoning.Reach
import Reasoning.MemCascade
import Reasoning.Storage
import Reasoning.TransientStorage

open Ethereum Ethereum.EVM

namespace Reasoning.Theory

/-- Reading a byte window extended by an adjacent word write gives the
original window followed by that word. -/
theorem writeWord_read_append (mem : ByteArray) (start len : Nat) (word : UInt256)
    (positive : 0 < len) (bounded : len < 2 ^ 64) (within : start + len ≤ mem.size) :
    (writeWord mem (start + len) word).readWithPadding start (len + 32) =
      mem.readWithPadding start len ++ word.toByteArray := by
  have size := writeWord_sparse_size mem (start + len) word
  have gap : start + len - mem.size < USize.size := by
    rw [Nat.sub_eq_zero_of_le within]
    exact lt_usize 0 (by decide)
  rw [byteArray_readWithPadding_split_unbounded _ start len 32 positive (by decide)
    (by rw [size]; exact Nat.le_max_right _ _),
    writeWord_read_preserved_len _ _ _ _ _ gap (Or.inl ⟨le_rfl, within⟩) positive bounded,
    writeWord_sparse_read_back]

/-- Chronological word writes at a 32-byte stride, indexed from a common base. -/
def indexedWordWrites (base : Nat) (word : Nat → UInt256) (first : Nat) : Nat → List (Nat × UInt256)
  | 0 => []
  | count + 1 => (base + 32 * first, word first) :: indexedWordWrites base word (first + 1) count

theorem indexedWordWrites_atLeast (base : Nat) (word : Nat → UInt256) (first count : Nat) :
    ∀ w ∈ indexedWordWrites base word first count, base + 32 * first ≤ w.1 := by
  induction count generalizing first with
  | zero => simp [indexedWordWrites]
  | succ count ih =>
    intro w hw
    rcases List.mem_cons.mp hw with rfl | later
    · exact Nat.le_refl _
    · exact le_trans (by omega) (ih (first + 1) w later)

theorem writeCascade_grows (mem : ByteArray) (writes : List (Nat × UInt256)) :
    mem.size ≤ (writeCascade mem writes).size := by
  induction writes generalizing mem with
  | nil => exact Nat.le_refl _
  | cons w rest ih =>
    rw [writeCascade_cons]
    exact le_trans (by rw [writeWord_sparse_size]; exact Nat.le_max_left _ _) (ih _)

theorem memoryWordLoad_indexedWordWrites (mem : ByteArray) (base : Nat) (word : Nat → UInt256)
    (first count i : Nat) (inside : i < count) (fits : base + 32 * (first + i) < UInt256.size) :
    memoryWordLoad (writeCascade mem (indexedWordWrites base word first count))
      (UInt256.ofNat (base + 32 * (first + i))) = word (first + i) := by
  induction count generalizing mem first i with
  | zero => omega
  | succ count ih =>
    cases i with
    | zero =>
      simp only [Nat.add_zero, indexedWordWrites] at *
      have offset := UInt256.toNat_ofNat_of_lt fits
      apply mloadWordValue_of_readWithPadding
      · rw [offset, writeCascade_cons]
        calc
          base + 32 * first < (writeWord mem (base + 32 * first) (word first)).size := by
            rw [writeWord_sparse_size]
            exact lt_of_lt_of_le (by omega) (Nat.le_max_right _ _)
          _ ≤ _ := writeCascade_grows _ _
      · rw [offset]
        apply sparseCascade_read_word
        intro w hw
        have later := indexedWordWrites_atLeast base word (first + 1) count w hw
        omega
    | succ i =>
      rw [show first + (i + 1) = first + 1 + i by omega] at fits ⊢
      exact ih (writeWord mem (base + 32 * first) (word first)) (first + 1) i (by omega) fits

end Reasoning.Theory

namespace Reasoning.Reach

open Reasoning.Theory

/-- Terminate with the exact padded memory window at the reached `REVERT`. -/
theorem RD.genRevExact {fork : Fork} {code : ByteArray} {env : ExecutionEnv} {gas : Sat256}
    {start : State} {pc aw off len : UInt256} {stack : List UInt256}
    {mem rdata : ByteArray} {accounts : AccountMap} {steps cost : Nat}
    (reached : RD fork code env gas start pc (off :: len :: stack) mem aw rdata accounts steps cost)
    (op : decode code pc = some (.REVERT, .none)) (fits : stack.length ≤ 1024) :
    RDrevExact fork code gas start (mem.readWithPadding off.toNat len.toNat) := by
  rcases reached with oog | ⟨s, trace, hcode, hpc, hstack, hgas, hsteps, hcost, hmem, hwords, _, _, _, _⟩
  · exact Or.inl oog
  · have costs : memoryExpansionCost s .REVERT = memExpansionCost aw off len := by
      simp only [memoryExpansionCost, memoryExpansionCost.μᵢ', hwords, hstack,
        List.getElem!_cons_zero, List.getElem!_cons_succ, M, memExpansionCost]
    have step := revert_xstep (fork := fork) hcode hpc op hstack fits
    rw [costs, hmem] at step
    by_cases short : gas.toNat < cost + memExpansionCost aw off len
    · have fails : s.machineState.gasAvailable.toNat < memExpansionCost aw off len := by
        rw [hgas, Sat256.subNat_toNat]
        omega
      rw [if_pos fails] at step
      have fuel : gas.toNat + 1 - steps = (gas.toNat - steps) + 1 := by omega
      exact Or.inl (trace.trans (by
        rw [fuel]
        exact Ethereum.EVM.Xstep_X_X_except _ s _ _ step))
    · exact Or.inr ⟨_, trace.trans (stepHaltRevert hgas step hsteps (by omega))⟩

/-- Follow the usual `RETURNDATASIZE; PUSH0; PUSH0; RETURNDATACOPY;
RETURNDATASIZE; PUSH0; REVERT` idiom with the exact bytes, not just status. -/
theorem RD.revertFullReturnData {fork : Fork} {code : ByteArray} {env : ExecutionEnv} {gas : Sat256}
    {start : State} {pc aw : UInt256} {stack : List UInt256}
    {mem output : ByteArray} {accounts : AccountMap} {steps cost : Nat}
    (reached : RD fork code env gas start pc stack mem aw output accounts steps cost)
    (d0 : decode code pc = some (.RETURNDATASIZE, .none))
    (d1 : decode code (pc + ⟨1⟩) = some (.PUSH0, .none))
    (d2 : decode code (pc + ⟨1⟩ + ⟨1⟩) = some (.PUSH0, .none))
    (d3 : decode code (pc + ⟨1⟩ + ⟨1⟩ + ⟨1⟩) = some (.RETURNDATACOPY, .none))
    (d4 : decode code (pc + ⟨1⟩ + ⟨1⟩ + ⟨1⟩ + ⟨1⟩) = some (.RETURNDATASIZE, .none))
    (d5 : decode code (pc + ⟨1⟩ + ⟨1⟩ + ⟨1⟩ + ⟨1⟩ + ⟨1⟩) = some (.PUSH0, .none))
    (d6 : decode code (pc + ⟨1⟩ + ⟨1⟩ + ⟨1⟩ + ⟨1⟩ + ⟨1⟩ + ⟨1⟩) = some (.REVERT, .none))
    (fits : output.size < UInt256.size) (room : stack.length + 3 ≤ 1024) :
    RDrevExact fork code gas start output := by
  have size := UInt256.toNat_ofNat_of_lt fits
  let len := UInt256.ofNat output.size
  let copiedMem := output.write 0 mem 0 len.toNat
  let copiedWords := UInt256.ofNat (MachineState.M aw.toNat 0 len.toNat)
  have length := reached.returndatasize d0 (by omega)
  have source := length.push0 d1 (by simpa only [List.length_cons] using (show stack.length + 2 ≤ 1024 by omega))
  have args := source.push0 d2 (by simpa only [List.length_cons] using room)
  have inBounds : 0 + len.toNat ≤ output.size := by rw [Nat.zero_add, size]
  have copied := RD.returndatacopy (Cₘ copiedWords - Cₘ aw) copiedMem copiedWords args
    d3 inBounds rfl rfl rfl (by omega)
  have revertSize := copied.returndatasize d4 (by omega)
  have revertArgs := revertSize.push0 d5
    (by simpa only [List.length_cons] using (show stack.length + 2 ≤ 1024 by omega))
  have halted := revertArgs.genRevExact d6 (by omega)
  change RDrevExact _ _ _ _ (copiedMem.readWithPadding 0 len.toNat) at halted
  simpa only [copiedMem, len, size, readWithPadding_write_full_zero] using halted

end Reasoning.Reach

namespace Reasoning.VyperCalls

open Reasoning.Theory

/-- Vyper tests whether the wrapped difference exceeded its minuend. -/
theorem subCheck_ok_iff {a b : UInt256} :
    UInt256.gt (UInt256.sub a b) a = ⟨0⟩ ↔ b.toNat ≤ a.toNat := by
  by_cases enough : b.toNat ≤ a.toNat
  · exact ⟨fun _ => enough, fun _ => ugt_zero (by rw [usub_toNat enough]; exact Nat.sub_le ..)⟩
  · have gt : a.toNat < (UInt256.sub a b).toNat := by
      rw [usub_toNat_underflow (Nat.lt_of_not_ge enough)]
      have bound : b.toNat < UInt256.size := b.val.isLt
      omega
    rw [ugt_one gt]
    simp [enough, show (⟨1⟩ : UInt256) ≠ ⟨0⟩ from by decide]

end Reasoning.VyperCalls
