import Reasoning.MemCascade

/-! Byte-window observations of EquiVM's existing sparse writes. These lemmas
    are kept together for promotion to EquiVM's reasoning library. -/

open Ethereum Ethereum.EVM

namespace Reasoning.Theory

private def byteAt (b : ByteArray) (i : Nat) : UInt8 := b.data[i]?.getD 0

private theorem zeroData (n : Nat) : (ByteArray.zeroes n).data = Array.replicate n 0 := by
  unfold ByteArray.zeroes
  rfl

private theorem byteAt_zero (n i : Nat) : byteAt (ByteArray.zeroes n) i = 0 := by
  simp only [byteAt, zeroData, Array.getElem?_replicate]
  split <;> rfl

private theorem byteAt_append (a b : ByteArray) (i : Nat) :
    byteAt (a ++ b) i = if i < a.size then byteAt a i else byteAt b (i - a.size) := by
  simp only [byteAt, ByteArray.data_append, Array.getElem?_append]
  change (if i < a.size then a.data[i]? else b.data[i - a.size]?).getD 0 = _
  split <;> rfl

private theorem byteAt_extract (a : ByteArray) (lo hi i : Nat) :
    byteAt (a.extract lo hi) i =
      if i < min hi a.size - lo then byteAt a (lo + i) else 0 := by
  simp only [byteAt, ByteArray.data_extract, Array.getElem?_extract]
  change (if i < min hi a.size - lo then a.data[lo + i]? else none).getD 0 = _
  split <;> rfl

private theorem padded_get (a : ByteArray) (off len i : Nat) :
    (a.readWithPadding off len).data[i]? = if i < len then some (byteAt a (off + i)) else none := by
  rw [readWithPadding_eq_padded_extract', byteArray_extract'_eq_extract]
  simp only [ByteArray.data_append, Array.getElem?_append, ByteArray.data_extract,
    Array.getElem?_extract, Array.size_extract, zeroData, Array.getElem?_replicate]
  change (if i < min (off + len) a.size - off then
    (if i < min (off + len) a.size - off then a.data[off + i]? else none) else
    if i - (min (off + len) a.size - off) < len - (a.extract off (off + len)).size
    then some 0 else none) = _
  rw [ByteArray.size_extract]
  by_cases h : i < min (off + len) a.size - off
  · have hi : off + i < a.size := by omega
    rw [if_pos h, if_pos h, if_pos (by omega : i < len), byteAt, Array.getElem?_eq_getElem hi]
    rfl
  · rw [if_neg h]
    by_cases inside : i < len
    · have outside : a.size ≤ off + i := by omega
      rw [if_pos (by omega), if_pos inside, byteAt, Array.getElem?_eq_none outside]
      rfl
    · rw [if_neg (by omega), if_neg inside]

private theorem readCongr (a b : ByteArray) (pos len : Nat)
    (eq : ∀ i, pos ≤ i → i < pos + len → byteAt a i = byteAt b i) :
    a.readWithPadding pos len = b.readWithPadding pos len := by
  apply ByteArray.ext
  apply Array.ext_getElem?
  intro i
  rw [padded_get, padded_get]
  split
  · rw [eq _ (by omega) (by omega)]
  · rfl

/-- The length of a padded read, including when it crosses the end of memory. -/
theorem readWithPadding_size_exact (mem : ByteArray) (pos len : Nat) :
    (mem.readWithPadding pos len).size = len := by
  rw [readWithPadding_eq_padded_extract', byteArray_extract'_eq_extract, ByteArray.size_append,
    ByteArray_zeroes_size, ByteArray.size_extract]
  omega

/-- Adjacent padded reads split at any point, without requiring the entire
window to be present in memory. -/
theorem readWithPadding_split_any (mem : ByteArray) (pos n m : Nat) :
    mem.readWithPadding pos (n + m) =
      mem.readWithPadding pos n ++ mem.readWithPadding (pos + n) m := by
  apply ByteArray.ext
  apply Array.ext_getElem?
  intro i
  rw [padded_get, ByteArray.data_append, Array.getElem?_append,
    show (mem.readWithPadding pos n).data.size = n from readWithPadding_size_exact _ _ _, padded_get, padded_get]
  by_cases left : i < n
  · rw [if_pos left, if_pos left, if_pos (by omega : i < n + m)]
  · rw [if_neg left]
    by_cases total : i < n + m
    · rw [if_pos total, if_pos (by omega : i - n < m),
        show pos + n + (i - n) = pos + i by omega]
    · rw [if_neg total, if_neg (by omega : ¬ i - n < m)]

/-- The middle field of a serialized prefix, field and suffix. -/
theorem extract_append_field (head field suffix : ByteArray) :
    (head ++ field ++ suffix).extract head.size (head.size + field.size) = field := by
  rw [extract_append_left _ _ _ _ (by rw [ByteArray.size_append]),
    extract_append_right_window _ _ _ _ (Nat.le_refl _), Nat.sub_self, Nat.add_sub_cancel_left,
    byteArray_extract_self]

theorem readWithPadding_append_field (head field suffix : ByteArray) :
    (head ++ field ++ suffix).readWithPadding head.size field.size = field := by
  by_cases empty : field.size = 0
  · rw [empty, byteArray_readWithPadding_zero, byteArray_eq_empty_of_size_eq_zero _ empty]
  rw [readWithPadding_eq_extract_unbounded _ _ _ (by omega) (by simp only [ByteArray.size_append]; omega)]
  exact extract_append_field head field suffix

/-- Reading a subwindow of a padded read translates the offset, including
bytes that were implicitly zero in the original memory. -/
theorem readWithPadding_subwindow (mem : ByteArray) (base size off len : Nat)
    (within : off + len ≤ size) :
    (mem.readWithPadding base size).readWithPadding off len = mem.readWithPadding (base + off) len := by
  apply ByteArray.ext
  apply Array.ext_getElem?
  intro i
  rw [padded_get, padded_get]
  by_cases inside : i < len
  · rw [if_pos inside, if_pos inside, byteAt, padded_get, if_pos (show off + i < size by omega)]
    simp only [Option.getD_some, byteAt, Nat.add_assoc]
  · rw [if_neg inside, if_neg inside]

/-- Calldata and memory readers agree even past the end of the source. -/
theorem readBytes32_eq_readWithPadding (mem : ByteArray) (off : Nat) :
    mem.readBytes off 32 = mem.readWithPadding off 32 := by
  rw [readWithPadding_eq_padded_extract', byteArray_extract'_eq_extract]
  unfold ByteArray.readBytes
  have copied : mem.copySlice off ByteArray.empty 0 32 = mem.extract off (off + 32) := by
    apply ByteArray.ext
    rw [ByteArray.data_copySlice, ByteArray.data_extract]
    simp
  have fallback : ByteArray.mk ((mem.toList.drop off).take 32).toArray = mem.extract off (off + 32) := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop, Nat.add_sub_cancel_left]
    simp only [List.toList_toArray, byteArray_toList_eq]
  split <;> first | rw [copied] | rw [fallback]
  all_goals rw [ByteArray.size_extract]; congr 2 <;> omega

/-- `CALLDATALOAD` of a complete word immediately after a serialized prefix. -/
theorem readBytes32_append_word (head suffix : ByteArray) (word : UInt256) :
    uInt256OfByteArray ((head ++ word.toByteArray ++ suffix).readBytes head.size 32) = word := by
  rw [readBytes32_eq_readWithPadding,
    ← toByteArray_size word, readWithPadding_append_field, uInt256OfByteArray_toByteArray]

private theorem spliceByte (src base : ByteArray) (s d n i : Nat)
    (hs : s + n ≤ src.size) (hd : d ≤ base.size) :
    byteAt (base.extract 0 d ++ src.extract s (s + n) ++ base.extract (d + n) base.size) i =
      if i < d then byteAt base i else if i < d + n then byteAt src (s + (i - d))
      else byteAt base i := by
  simp only [byteAt_append, byteAt_extract, ByteArray.size_append, ByteArray.size_extract,
    Nat.min_eq_left hs, Nat.min_eq_left hd, Nat.min_self, Nat.sub_zero]
  have n' : s + n - s = n := by omega
  rw [n']
  by_cases h : i < d
  · simp [h, show i < d + n by omega]
  · rw [if_neg h]
    by_cases j : i < d + n
    · simp [h, j, show i - d < n by omega]
    · simp only [h, j, if_false]
      by_cases last : i < base.size
      · rw [if_pos (by omega), show d + n + (i - (d + n)) = i by omega]
      · rw [if_neg (by omega), byteAt, Array.getElem?_eq_none (Nat.le_of_not_gt last)]
        rfl

private theorem byteAt_past (arr : ByteArray) (i : Nat) (past : arr.size ≤ i) :
    byteAt arr i = 0 := by
  rw [byteAt, Array.getElem?_eq_none past]
  rfl

private theorem byteAt_zero_extend (arr : ByteArray) (len i : Nat) :
    byteAt (arr ++ ByteArray.zeroes len) i = byteAt arr i := by
  rw [byteAt_append]
  split
  · rfl
  · rename_i h
    rw [byteAt_zero, byteAt_past arr i (Nat.le_of_not_gt h)]

private theorem write_splice (src base : ByteArray) (s d n : Nat)
    (positive : n ≠ 0) (available : s < src.size) :
    let active := min n (src.size - s)
    let padding := min base.size (d + n) - (d + active)
    let target := base ++ ByteArray.zeroes (d - base.size)
    let source := src ++ ByteArray.zeroes padding
    let width := active + padding
    src.write s base d n =
      target.extract 0 d ++ source.extract s (s + width) ++ target.extract (d + width) target.size := by
  let active := min n (src.size - s)
  let padding := min base.size (d + n) - (d + active)
  let target := base ++ ByteArray.zeroes (d - base.size)
  let source := src ++ ByteArray.zeroes padding
  let width := active + padding
  change src.write s base d n =
    target.extract 0 d ++ source.extract s (s + width) ++ target.extract (d + width) target.size
  have normalized : src.write s base d n = source.copySlice s target d width := by
    unfold ByteArray.write
    rw [if_neg positive, if_neg (Nat.not_le_of_lt available)]
  have sourceSize : source.data.size = src.size + padding := by
    change (src ++ ByteArray.zeroes padding).size = _
    rw [ByteArray.size_append, ByteArray_zeroes_size]
  have copyWidth : min width (source.data.size - s) = width := by
    rw [sourceSize]
    apply Nat.min_eq_left
    dsimp only [width, active]
    omega
  rw [normalized, ByteArray.copySlice_eq_append, copyWidth]
  rfl

private theorem pastWriteByte (src base : ByteArray) (s d n i : Nat) (past : src.size ≤ s) :
    byteAt (src.write s base d n) i =
      if d ≤ i ∧ i < d + n then 0 else byteAt base i := by
  by_cases nonempty : n = 0
  · subst n
    simp [ByteArray.write]
  let clip := min n (base.size - d)
  let dest := min d base.size
  have clipSize : (ByteArray.zeroes clip).size = clip := ByteArray_zeroes_size _
  have decomposition : src.write s base d n =
      base.extract 0 dest ++ (ByteArray.zeroes clip).extract 0 clip ++
        base.extract (dest + clip) base.size := by
    apply ByteArray.ext
    simp only [ByteArray.write, if_neg nonempty, if_pos past,
      dest, clip, ByteArray.data_copySlice, ByteArray.data_append, ByteArray.data_extract,
      Nat.zero_add, Nat.sub_zero]
    rw [Nat.min_eq_left (show clip ≤ (ByteArray.zeroes clip).data.size from clipSize.ge)]
    rfl
  rw [decomposition]
  have hit := spliceByte (ByteArray.zeroes clip) base 0 dest clip i
    (by simpa using clipSize.ge) (Nat.min_le_right d base.size)
  simp only [Nat.zero_add, byteAt_zero] at hit
  rw [hit]
  by_cases past : base.size ≤ i
  · have dead : byteAt base i = 0 := by
      rw [byteAt, Array.getElem?_eq_none past]; rfl
    rw [dead]
    split <;> split <;> simp
  · have before : i < base.size := by omega
    by_cases early : i < d
    · rw [if_pos (by dsimp [dest]; omega), if_neg (by omega)]
    · rw [if_neg (by dsimp [dest]; omega)]
      have h : i < dest + clip ↔ i < d + n := by dsimp [dest, clip]; omega
      simp only [h, Nat.le_of_not_gt early, true_and]

private theorem writeByte (src base : ByteArray) (s d n i : Nat) :
    byteAt (src.write s base d n) i =
      if d ≤ i ∧ i < d + n then byteAt src (s + (i - d)) else byteAt base i := by
  by_cases hn : n = 0
  · simp [hn, byteArray_write_len_zero, show ¬ (d ≤ i ∧ i < d) by omega]
  by_cases hs : src.size ≤ s
  · rw [pastWriteByte _ _ _ _ _ _ hs, byteAt_past src _ (by omega)]
  let active := min n (src.size - s)
  let padding := min base.size (d + n) - (d + active)
  let target := base ++ ByteArray.zeroes (d - base.size)
  let source := src ++ ByteArray.zeroes padding
  let width := active + padding
  have sourceSize : source.size = src.size + padding := by
    simp only [source, ByteArray.size_append, ByteArray_zeroes_size]
  have targetSize : target.size = base.size + (d - base.size) := by
    simp only [target, ByteArray.size_append, ByteArray_zeroes_size]
  have spliced : src.write s base d n =
      target.extract 0 d ++ source.extract s (s + width) ++ target.extract (d + width) target.size :=
    write_splice src base s d n hn (by omega)
  rw [spliced, spliceByte _ _ _ _ _ _ (by dsimp [width, active]; omega) (by omega)]
  simp only [source, target, byteAt_zero_extend]
  have widened : d + width ≤ d + n := by dsimp [width, padding, active]; omega
  by_cases before : i < d
  · rw [if_pos before, if_neg (by omega)]
  rw [if_neg before]
  by_cases inside : i < d + width
  · rw [if_pos inside, if_pos (by omega)]
  rw [if_neg inside]
  by_cases requested : i < d + n
  · rw [if_pos (by omega)]
    have covered : min base.size (d + n) ≤ d + width := by dsimp [width, padding]; omega
    have clipped : src.size ≤ s + (i - d) := by dsimp [width, active] at inside; omega
    rw [byteAt_past base i (by omega), byteAt_past src _ clipped]
  · rw [if_neg (by omega)]

/-- Padded bytes outside an EVM write window are unchanged, even if the
requested source or destination is not backed by memory yet. -/
theorem readWithPadding_write_disjoint (src base : ByteArray) (s d n pos len : Nat)
    (apart : pos + len ≤ d ∨ d + n ≤ pos) :
    (src.write s base d n).readWithPadding pos len = base.readWithPadding pos len := by
  apply readCongr
  intro i lo hi
  rw [writeByte, if_neg (by omega)]

theorem readWithPadding_writeWord_disjoint (base : ByteArray) (d : Nat) (w : UInt256) (pos len : Nat)
    (apart : pos + len ≤ d ∨ d + 32 ≤ pos) :
    (writeWord base d w).readWithPadding pos len = base.readWithPadding pos len :=
  readWithPadding_write_disjoint _ _ _ _ _ _ _ apart

/-- A subwindow of a write observes the padded bytes of its source. Missing
source bytes read back as zero, regardless of memory growth. -/
theorem readWithPadding_write_inside (src base : ByteArray) (s d n off len : Nat)
    (within : off + len ≤ n) :
    (src.write s base d n).readWithPadding (d + off) len = src.readWithPadding (s + off) len := by
  apply ByteArray.ext
  apply Array.ext_getElem?
  intro i
  rw [padded_get, padded_get]
  split
  · rw [writeByte, if_pos (by omega), show d + off + i - d = off + i by omega, Nat.add_assoc]
  · rfl

/-- Take a padded prefix after an in-bounds word write by first taking the
prefix, then patching the word. The original memory can extend beyond it. -/
theorem readWithPadding_writeWord_prefix (mem : ByteArray) (off len : Nat) (word : UInt256)
    (inside : off + 32 ≤ len) :
    (writeWord mem off word).readWithPadding 0 len =
      writeWord (mem.readWithPadding 0 len) off word := by
  have size : (writeWord (mem.readWithPadding 0 len) off word).size = len := by
    rw [writeWord_sparse_size, readWithPadding_size_exact, Nat.max_eq_left inside]
  apply ByteArray.ext
  apply Array.ext_getElem?
  intro i
  rw [padded_get, Nat.zero_add]
  by_cases hi : i < len
  · have hb : i < (writeWord (mem.readWithPadding 0 len) off word).data.size := by
      change i < (writeWord (mem.readWithPadding 0 len) off word).size
      rwa [size]
    rw [if_pos hi]
    have live : (writeWord (mem.readWithPadding 0 len) off word).data[i]? =
        some (byteAt (writeWord (mem.readWithPadding 0 len) off word) i) := by
      simp only [byteAt, Array.getElem?_eq_getElem hb, Option.getD_some]
    rw [live]
    simp only [writeWord, writeByte]
    have prefixByte : byteAt (mem.readWithPadding 0 len) i = byteAt mem i := by
      simp only [byteAt, padded_get, if_pos hi, Nat.zero_add, Option.getD_some]
    rw [prefixByte]
  · rw [if_neg hi, Array.getElem?_eq_none (show (writeWord (mem.readWithPadding 0 len) off word).data.size ≤ i by
      change (writeWord (mem.readWithPadding 0 len) off word).size ≤ i
      rw [size]
      exact Nat.le_of_not_gt hi)]

theorem readWithPadding_writeCascade_prefix (mem : ByteArray) (len : Nat) (writes : List (Nat × UInt256))
    (inside : ∀ p ∈ writes, p.1 + 32 ≤ len) :
    (writeCascade mem writes).readWithPadding 0 len = writeCascade (mem.readWithPadding 0 len) writes := by
  induction writes generalizing mem with
  | nil => rfl
  | cons pair tail ih =>
    rcases pair with ⟨off, word⟩
    simp only [writeCascade_cons]
    rw [ih _ (fun p h => inside p (List.mem_cons_of_mem _ h)),
      readWithPadding_writeWord_prefix _ _ _ _ (inside _ (List.mem_cons_self ..))]

/-- Copying from the end of calldata clears just the requested destination
window (with implicit zero padding if it is outside memory). -/
theorem readWithPadding_write_past_source (src base : ByteArray) (s d n : Nat) (past : src.size ≤ s) :
    (src.write s base d n).readWithPadding d n = ByteArray.zeroes n := by
  apply ByteArray.ext
  apply Array.ext_getElem?
  intro i
  rw [padded_get, zeroData, Array.getElem?_replicate]
  split
  · rw [pastWriteByte _ _ _ _ _ _ past, if_pos (by omega)]
  · rfl

/-- The portion backed by real source bytes is materialized at the destination. -/
theorem byteArray_write_size_of_live_prefix (src base : ByteArray) (s d n live : Nat)
    (positive : 0 < live) (requested : live ≤ n) (available : s + live ≤ src.size) :
    d + live ≤ (src.write s base d n).size := by
  let active := min n (src.size - s)
  let padding := min base.size (d + n) - (d + active)
  let target := base ++ ByteArray.zeroes (d - base.size)
  let source := src ++ ByteArray.zeroes padding
  let width := active + padding
  have spliced : src.write s base d n =
      target.extract 0 d ++ source.extract s (s + width) ++ target.extract (d + width) target.size :=
    write_splice src base s d n (by omega) (by omega)
  rw [spliced, ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract,
    show target.size = base.size + (d - base.size) by simp [target, ByteArray_zeroes_size],
    show source.size = src.size + padding by simp [source, ByteArray_zeroes_size]]
  dsimp [width, active]
  omega

end Reasoning.Theory
