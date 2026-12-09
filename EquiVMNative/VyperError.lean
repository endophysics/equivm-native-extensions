import EquiVMNative.TraceSyntax
import EquiVMNative.TraceLemmas
import EquiVMNative.ByteWindows

namespace EquiVMNative

open Ethereum Ethereum.EVM Reasoning.Reach Reasoning.Theory

private abbrev errorMemory (mem : ByteArray) (off n : Nat) (msg : UInt256) : ByteArray :=
  writeWord (writeWord (writeWord mem (off + 96) ⟨32⟩) off (UInt256.ofNat n)) (off + 32) msg

private abbrev errorCopy (mem : ByteArray) (off n : Nat) (msg : UInt256) : ByteArray :=
  (errorMemory mem off n msg).write off (errorMemory mem off n msg) (off + 128) (32 + n)

private abbrev errorPad (mem : ByteArray) (env : ExecutionEnv) (off n : Nat) (msg : UInt256) : ByteArray :=
  env.calldata.write (UInt256.ofNat env.calldata.size).toNat (errorCopy mem off n msg)
    (off + 160 + n) (32 - n)

private theorem copiedLength (mem : ByteArray) (off n : Nat) (msg : UInt256)
    (fits : off + 128 < UInt256.size) :
    memoryWordLoad (errorCopy mem off n msg) (UInt256.ofNat (off + 128)) = UInt256.ofNat n := by
  rw [memoryWordLoad_eq_readWithPadding, UInt256.toNat_ofNat_of_lt fits]
  change UInt256.ofNat (fromByteArrayBigEndian ((errorCopy mem off n msg).readWithPadding
    (off + 128 + 0) 32)) = _
  unfold errorCopy
  rw [readWithPadding_write_inside _ _ _ _ _ 0 32 (by omega)]
  dsimp only [errorMemory]
  rw [readWithPadding_writeWord_disjoint _ (off + 32) _ _ _ (Or.inl (by omega))]
  simp only [Nat.add_zero]
  rw [writeWord_sparse_read_back, fromByteArrayBigEndian_toByteArray, u256_ofNat_toNat]

private theorem paddedLength (mem : ByteArray) (env : ExecutionEnv) (off n : Nat) (msg : UInt256)
    (fits : off + 128 < UInt256.size) :
    memoryWordLoad (errorPad mem env off n msg) (UInt256.ofNat (off + 128)) = UInt256.ofNat n := by
  rw [memoryWordLoad_eq_readWithPadding, errorPad,
    readWithPadding_write_disjoint _ _ _ _ _ _ _ (Or.inl (by rw [UInt256.toNat_ofNat_of_lt fits]; omega)),
    ← memoryWordLoad_eq_readWithPadding]
  exact copiedLength mem off n msg fits

def vyperErrorPayload (n : Nat) (msg : UInt256) : ByteArray :=
  ⟨#[0x08, 0xc3, 0x79, 0xa0]⟩ ++
  (⟨32⟩ : UInt256).toByteArray ++ (UInt256.ofNat n).toByteArray ++
  msg.toByteArray.extract 0 n ++ ByteArray.zeroes (32 - n)

private theorem exactPayload (mem : ByteArray) (env : ExecutionEnv) (off n : Nat)
    (msg : UInt256) (positive : 0 < n) (small : n ≤ 32) (fits : env.calldata.size < UInt256.size) :
    (writeWord (errorPad mem env off n msg) (off + 64) ⟨0x08c379a0⟩).readWithPadding
      (off + 92) 100 = vyperErrorPayload n msg := by
  let pad := errorPad mem env off n msg
  let finish := writeWord pad (off + 64) ⟨0x08c379a0⟩
  have selector : finish.readWithPadding (off + 92) 4 = ⟨#[0x08, 0xc3, 0x79, 0xa0]⟩ := by
    change (writeWord pad (off + 64) ⟨0x08c379a0⟩).readWithPadding ((off + 64) + 28) 4 = _
    rw [writeWord_sparse_read_window _ _ _ _ _ (by decide) (by decide) (by decide)]
    native_decide
  have abiOffset : finish.readWithPadding (off + 96) 32 = (⟨32⟩ : UInt256).toByteArray := by
    dsimp only [finish, pad, errorPad, errorCopy, errorMemory]
    rw [readWithPadding_writeWord_disjoint _ (off + 64) _ _ _ (Or.inr (by omega)),
      readWithPadding_write_disjoint _ _ _ (off + 160 + n) _ _ _ (Or.inl (by omega)),
      readWithPadding_write_disjoint _ _ _ (off + 128) _ _ _ (Or.inl (by omega)),
      readWithPadding_writeWord_disjoint _ (off + 32) _ _ _ (Or.inr (by omega)),
      readWithPadding_writeWord_disjoint _ off _ _ _ (Or.inr (by omega)),
      writeWord_sparse_read_back]
  have lengthWord : finish.readWithPadding (off + 128) 32 = (UInt256.ofNat n).toByteArray := by
    dsimp only [finish, pad, errorPad, errorCopy, errorMemory]
    rw [readWithPadding_writeWord_disjoint _ (off + 64) _ _ _ (Or.inr (by omega)),
      readWithPadding_write_disjoint _ _ _ (off + 160 + n) _ _ _ (Or.inl (by omega))]
    change ((_ : ByteArray).write off _ (off + 128) (32 + n)).readWithPadding (off + 128 + 0) 32 = _
    rw [readWithPadding_write_inside _ _ _ _ _ 0 32 (by omega),
      readWithPadding_writeWord_disjoint _ (off + 32) _ _ _ (Or.inl (by omega))]
    simpa only [Nat.add_zero] using
      (writeWord_sparse_read_back (writeWord mem (off + 96) ⟨32⟩) off (UInt256.ofNat n))
  have text : finish.readWithPadding (off + 160) n = msg.toByteArray.extract 0 n := by
    dsimp only [finish, pad, errorPad, errorCopy, errorMemory]
    rw [readWithPadding_writeWord_disjoint _ (off + 64) _ _ _ (Or.inr (by omega)),
      readWithPadding_write_disjoint _ _ _ (off + 160 + n) _ _ _ (Or.inl (by omega))]
    change ((_ : ByteArray).write off _ (off + 128) (32 + n)).readWithPadding (off + 128 + 32) n = _
    rw [readWithPadding_write_inside _ _ _ _ _ 32 n (by omega),
      writeWord_sparse_read_window _ _ 0 _ _ (by omega) positive (by omega), Nat.zero_add]
  have zeros : finish.readWithPadding (off + 160 + n) (32 - n) = ByteArray.zeroes (32 - n) := by
    dsimp only [finish, pad, errorPad]
    rw [readWithPadding_writeWord_disjoint _ (off + 64) _ _ _ (Or.inr (by omega)),
      readWithPadding_write_past_source _ _ _ _ _ (by rw [UInt256.toNat_ofNat_of_lt fits])]
  change finish.readWithPadding (off + 92) 100 = _
  rw [show (100 : Nat) = 4 + 96 by decide, readWithPadding_split_any, selector]
  rw [show off + 92 + 4 = off + 96 by omega, show (96 : Nat) = 32 + 64 by decide,
    readWithPadding_split_any, abiOffset]
  rw [show off + 96 + 32 = off + 128 by omega, show (64 : Nat) = 32 + (n + (32 - n)) by omega,
    readWithPadding_split_any, lengthWord]
  rw [show off + 128 + 32 = off + 160 by omega, readWithPadding_split_any, text, zeros]
  simp only [vyperErrorPayload, ByteArray.append_assoc]

macro "finish_vyper_entry_revert " entry:term " from " mem:term ", " env:term " with " n:term ", " msg:term
    " at " off:term ", " fits:term ", " "(" lenOff:evmStep ")" ", " "(" textOff:evmStep ")" ", " "(" abiOff:evmStep ")" ", "
    "(" selectorOff:evmStep ")" ", " "(" endOff:evmStep ")" : term =>
  `(by
    have beforeMessage := evm_run $entry with [push1 ⟨32⟩, dup1, $abiOff, genMstore,
      push1 (UInt256.ofNat $n), $lenOff, genMstore]
    have withMessage := beforeMessage.pushConst (width := 32) (op := .PUSH32)
      $msg (by decide) (by native_decide) (by evm_ov)
    have copied := evm_run withMessage with [$textOff, genMstore, $lenOff, dup2,
      $abiOff, add, push1 (UInt256.ofNat (32 + $n)), dup3, dup3, genMcopy, dup1]
    have loaded := copied.mloadWord (by native_decide)
      (copiedLength $mem $off $n $msg (by decide)) (by evm_ov)
    have padded := evm_run loaded with [dup1, push1 ⟨32⟩, dup4, add, add,
      push1 ⟨31⟩, dup3, push0, sub, and, calldatasize, dup3, genCalldatacopy]
    have padLen := evm_run padded with [pop, pop, push1 ⟨31⟩, not, push1 ⟨31⟩, dup3]
    have reloaded := padLen.mloadWord (by native_decide)
      (paddedLength $mem $env $off $n $msg (by decide)) (by evm_ov)
    have beforeRevert := evm_run reloaded with [push1 ⟨32⟩, add, add, and, swap1, pop, swap1, pop, dup2, add,
      swap1, pop, push4 ⟨0x08c379a0⟩, $selectorOff, genMstore, dup1, push1 ⟨4⟩, add, $endOff]
    have halted := beforeRevert.genRevExact (by native_decide) (by evm_ov)
    exact exactPayload $mem $env $off $n $msg (by decide) (by decide) $fits ▸ halted)

end EquiVMNative
