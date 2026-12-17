import RelrWrite
import RelrCodec
open Aeneas Aeneas.Std Result relr_writer

namespace Relr.Extracted

private theorem little {w : Nat} (b : BitVec w) (n : Nat) (le : n * 8 ≤ w) :
    (b.toLEBytes.take n).map BitVec.toNat = octets n b.toNat := by
  induction n generalizing w with
  | zero => simp [octets]
  | succ n ih =>
    rw [BitVec.toLEBytes, ite_eq_left (by omega), List.take_succ_cons, List.map_cons, octets,
      ih _ (by omega)]
    have fit : (b >>> 8).toNat < 2 ^ (w - 8) := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by decide),
        ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      exact b.isLt
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt fit,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private def padded (data : Slice Std.U64) (slots : Nat) :=
  data.val.map UScalar.val ++ List.replicate (slots - data.val.length) 1

private theorem single (t : RelrSlots) (data : Slice Std.U64) (i x : Nat) (xs : List Nat)
    (pick : (padded data t.slots.val).drop i = x :: xs)
    (size : t.size.val ≤ 8) (len : t.count.val = data.val.length) :
    (slotBytes t data i).length = t.size.val ∧
    (slotBytes t data i).map UScalar.val = octets t.size.val x := by
  let word := if i < t.count.val then data.val[i]! else 1#u64
  have num : word.val = x := by
    have head := congrArg List.head? pick
    rw [List.head?_drop, List.head?_cons] at head
    unfold padded at head
    unfold word
    split
    · have h : i < data.val.length := by omega
      rw [List.getElem?_append_left (by simpa), List.getElem?_map, List.getElem?_eq_getElem h] at head
      simpa [List.getElem?_eq_getElem h] using head
    · rw [List.getElem?_append_right (by simp; omega), List.getElem?_replicate] at head
      split at head <;> simp_all
  unfold slotBytes
  rw [← List.map_take, List.map_map]
  constructor
  · simp [List.length_take, BitVec.toLEBytes_length]; omega
  · rw [← num]
    exact little word.bv t.size.val (by omega)

private theorem replaceStep (file bs : List Std.U8) (i : Nat) (room : i + bs.length ≤ file.length) :
    let next := file.setSlice! i bs
    next.take (i + bs.length) = file.take i ++ bs ∧
    ∀ j, i + bs.length ≤ j → next.drop j = file.drop j := by
  simp only [List.setSlice!, Nat.min_eq_left (show bs.length ≤ file.length - i by omega),
    List.take_length]
  have size : (file.take i ++ bs).length = i + bs.length := by simp; omega
  constructor
  · rw [← size, List.take_left]
  · intro j h
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, size,
      List.drop_drop, Nat.add_sub_of_le h]

private theorem contiguous (t : RelrSlots) (data : Slice Std.U64) (file : List Std.U8)
    (size : t.size.val ≤ 8) (len : t.count.val = data.val.length)
    (room : t.offset.val + t.slots.val * t.size.val ≤ file.length)
    (i n : Nat) (xs : List Nat) (left : i + n = t.slots.val)
    (pick : (padded data t.slots.val).drop i = xs) (num : xs.length = n) :
    (writeBytes t data i file n).map UScalar.val =
      (file.take (t.offset.val + i * t.size.val)).map UScalar.val ++
      serialize t.size.val false xs ++
      (file.drop (t.offset.val + t.slots.val * t.size.val)).map UScalar.val := by
  induction n generalizing i file xs with
  | zero =>
    have si : i = t.slots.val := by omega
    rw [List.eq_nil_of_length_eq_zero num, si, writeBytes, serialize, List.append_nil,
      ← List.map_append, List.take_append_drop]
  | succ n ih =>
    cases xs with
    | nil => simp at num
    | cons x xs =>
      obtain ⟨width, val⟩ := single t data i x xs pick size len
      have advance : t.offset.val + (i + 1) * t.size.val =
          t.offset.val + i * t.size.val + (slotBytes t data i).length := by
        rw [width, Nat.succ_mul, Nat.add_assoc]
      have le := Nat.mul_le_mul_right t.size.val (show i + 1 ≤ t.slots.val by omega)
      have step := replaceStep file (slotBytes t data i) (t.offset.val + i * t.size.val) (by omega)
      have next : (padded data t.slots.val).drop (i+1) = xs := by
        rw [← List.drop_drop, pick, List.drop_succ_cons, List.drop_zero]
      rw [writeBytes, ih (file.setSlice! (t.offset.val + i * t.size.val) (slotBytes t data i)) (by simpa using room) (i+1) xs (by omega) next (by simpa using num),
        advance, step.1, step.2 _ (by omega), List.map_append, val, serialize]
      simp [order]

def fileBytes (file : Slice Std.U8) (offset bytes width : Nat) (words : List Nat) :=
  (file.val.take offset).map UScalar.val ++
    serialize width false (words ++ List.replicate (bytes / width - words.length) 1) ++
    (file.val.drop (offset + bytes)).map UScalar.val

theorem noSection (out : Slice Std.U8) (l : Layout) (data : Option Settled) :
    relr_writer.section out l ⟨none⟩ data = ok (.Ok (), out) := by rfl

theorem skipped (out : Slice Std.U8) (l : Layout) (i : Std.Usize) (sec : Section)
    (data : Option Settled) (get : l.outsecs.index_usize i = ok sec)
    (skip : sec.nobits ∨ data = none) :
    relr_writer.section out l ⟨some i⟩ data =
      ok (if sec.nobits then core.result.Result.Ok () else .Err (), out) := by
  simp only [relr_writer.section, get, bind_ok, Section.is_nobits]
  cases h : sec.nobits <;> simp_all

theorem writeFile (file : Slice Std.U8) (l : Layout) (i : Std.Usize) (sec : Section)
    (get : l.outsecs.index_usize i = ok sec) (backed : sec.nobits = false)
    (data : Slice Std.U64) (width : Std.Usize) (cast : UScalar.cast .Usize l.arch = width)
    (pos : width.val ≠ 0) (size : width.val ≤ 8) :
    relr_writer.section file l ⟨some i⟩ (some data) ⦃ result out =>
      match result with
      | .Err _ => ¬ Fits sec.offset sec.size width data.len file.len ∧ out = file
      | .Ok () => Fits sec.offset sec.size width data.len file.len ∧
        out.val.map UScalar.val =
          fileBytes file sec.offset.val sec.size.val width.val (data.val.map UScalar.val) ⦄ := by
  simp only [relr_writer.section, get, bind_ok, Section.is_nobits, backed, Bool.false_eq_true,
    ↓reduceIte, Settled.words, Arch.word_size, lift, cast]
  apply WP.spec_bind (admission sec.offset sec.size width data.len file.len pos)
  intro plan h
  cases plan with
  | none => simpa using h
  | some t =>
    obtain ⟨fits, off, sz, count, slots⟩ := h
    have cap : data.val.length ≤ t.slots.val := by rw [slots]; simpa using fits.2.1
    have exactSize : t.slots.val * t.size.val = sec.size.val := by
      rw [slots, sz, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero fits.1)]
    have room : t.offset.val + t.slots.val * t.size.val ≤ file.val.length := by
      rw [off, exactSize]; simpa using fits.2.2
    have len : t.count.val = data.val.length := by rw [count]; simp
    have small : t.size.val ≤ 8 := by rw [sz]; exact size
    apply WP.spec_bind (writeAll t data file room small (by simpa using len.le))
    intro out eq
    apply (WP.spec_ok _).mpr
    refine ⟨fits, ?_⟩
    have num : (padded data t.slots.val).length = t.slots.val := by
      simp [padded]; omega
    rw [eq, contiguous t data file small len room 0 t.slots.val (padded data t.slots.val) (by simp) (by simp) num,
      exactSize]
    simp [padded, fileBytes, sz, off, slots]

#print axioms skipped
#print axioms writeFile
end Relr.Extracted
