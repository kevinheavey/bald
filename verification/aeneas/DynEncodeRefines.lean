import ElfReplaceDynsym.Funs
import DynBytes
import DynEncodeMir

/-! Relate the two nested production loops and their three-word array iterator
to the version records consumed by the independent reader proofs. -/
open Aeneas Aeneas.Std Result ControlFlow bald_elf_replace_dynsym imports
namespace Relr.Dynamic.Encode.Extracted
open Writer Dynamic.Extracted alloc.vec Requirements

def version (a : Version) : Aux := ⟨a.hash.val, a.flags.val, a.index.val, a.name.val⟩
def library (v : Library) : VerNeed := ⟨v.name.val, v.versions.val.map version⟩

private theorem words (xs : List Std.U32) (b : Vec Std.U8)
    (room : b.val.length + 4 * xs.length ≤ Std.Usize.max) :
    encode_loop0_loop0 ⟨xs⟩ b ⦃ out =>
      bytes out = bytes b ++ serialize 4 false (xs.map UScalar.val) ∧
      out.val.length = b.val.length + 4 * xs.length ⦄ := by
  induction xs generalizing b with
  | nil =>
    unfold encode_loop0_loop0
    rw [loop.eq_1]
    simp [encode_loop0_loop0.body, core.array.iter.IntoIter.next, serialize]
  | cons x xs ih =>
    rw [List.length_cons] at room
    obtain ⟨v, run, data, len⟩ := put32 b x (by omega)
    obtain ⟨out, next, bytesEq, size⟩ := returned (ih v (by omega))
    unfold encode_loop0_loop0 at next ⊢
    rw [loop.eq_1]
    simp [encode_loop0_loop0.body, core.array.iter.IntoIter.next, lift, run] at next ⊢
    rw [next]
    simp [bytesEq, data, size, len, serialize, order, Nat.mul_add]
    omega

private theorem versions (v : Vec Version) (i : Std.Usize) (xs : List Version) (b : Vec Std.U8)
    (tail : v.deref.val.drop i.val = xs)
    (room : b.val.length + 16 * xs.length ≤ Std.Usize.max) :
    encode_loop0_loop1 (enumerate v.deref i) b v ⦃ out =>
      bytes out = Mir.versions (bytes b) (xs.map version) ∧
      out.val.length = b.val.length + 16 * xs.length ⦄ := by
  induction xs generalizing i b with
  | nil =>
    have endIt := stop v.deref i tail
    unfold advance at endIt
    unfold encode_loop0_loop1
    rw [loop.eq_1]
    simp [encode_loop0_loop1.body, endIt, Mir.versions]
  | cons x xs ih =>
    rw [List.length_cons] at room
    obtain ⟨j, inc, _, more, rest, last⟩ := stepEnum v.deref i x xs tail
    unfold advance at more
    obtain ⟨b1, r1, e1, l1⟩ := put32 b x.hash (by omega)
    obtain ⟨b2, r2, e2, l2⟩ := put16 b1 x.flags (by omega)
    obtain ⟨b3, r3, e3, l3⟩ := put16 b2 x.index (by omega)
    obtain ⟨b4, r4, e4, l4⟩ := put32 b3 x.name (by omega)
    let z := if xs.isEmpty then 0#u32 else 16#u32
    have whenLast : j = v.len ↔ xs = [] :=
      by
        have he : v.len.val = v.deref.val.length := by simp [Vec.deref]
        rw [← last, ← he]
        exact ⟨UScalar.val_eq_of_eq, UScalar.eq_of_val_eq⟩
    have stride : (if j = v.len then ok 0#u32 else ok 16#u32) = ok z := by
      simp [whenLast, z, apply_ite]
    have zv : z.val = if xs.isEmpty then 0 else 16 := by unfold z; split <;> rfl
    obtain ⟨b5, r5, e5, l5⟩ := put32 b4 z (by omega)
    obtain ⟨out, next, data, size⟩ := returned (ih j b5 rest (by omega))
    unfold encode_loop0_loop1 at next ⊢
    rw [loop.eq_1]
    simp [encode_loop0_loop1.body, more, lift, r1, r2, r3, r4, inc, stride, r5] at next ⊢
    rw [next]
    simp [data, e5, e4, e3, e2, e1, zv, Mir.versions, Mir.aux, version]
    omega

private theorem stride (j n : Std.Usize) (x : Library) (xs : List Library)
    (last : j = n ↔ xs = []) (fits : xs ≠ [] → 16 + 16 * x.versions.val.length < 2^32) :
    ∃ z, (if j = n then ok 0#u32 else do
        let width ← 16#u32 * UScalar.cast .U32 x.versions.len
        16#u32 + width) = ok z ∧ z.val =
          if xs.isEmpty then 0 else (16 + 16 * (x.versions.val.length % 2^32)) % 2^32 := by
  by_cases done : xs = []
  · exact ⟨0#u32, by rw [ite_eq_left (last.mpr done)], by simp [done]⟩
  have bound := fits done
  let count := UScalar.cast .U32 x.versions.len
  have eq : count.val = x.versions.val.length % 2^32 := by
    simp [count, UScalar.cast_val_eq]
  have le : count.val ≤ x.versions.val.length := eq ▸ Nat.mod_le _ _
  obtain ⟨width, mul, size⟩ := returned (U32.mul_spec (x := 16#u32) (y := count)
    (by scalar_tac))
  change width.val = 16 * count.val at size
  obtain ⟨z, add, value⟩ := returned (U32.add_spec (x := 16#u32) (y := width)
    (by scalar_tac))
  change z.val = 16 + width.val at value
  refine ⟨z, ?_, ?_⟩
  · rw [ite_eq_right (mt last.mp done)]
    simp [← show count = UScalar.cast .U32 x.versions.len from rfl, mul, add]
  · rw [value, size, ← eq, Nat.mod_eq_of_lt (show 16 + 16 * count.val < 2^32 by omega)]
    simp [done]

def size : List Library → Nat
  | [] => 0
  | x :: xs => 16 + 16 * x.versions.val.length + size xs

def Fits : List Library → Prop
  | [] => True
  | x :: xs => (xs ≠ [] → 16 + 16 * x.versions.val.length < 2^32) ∧ Fits xs

private theorem libraries (v : Vec Library) (i : Std.Usize) (xs : List Library) (b : Vec Std.U8)
    (tail : v.deref.val.drop i.val = xs) (fits : Fits xs)
    (room : b.val.length + size xs ≤ Std.Usize.max) :
    encode_loop0 (enumerate v.deref i) v b ⦃ out =>
      bytes out = Mir.libraries (bytes b) (xs.map library) ⦄ := by
  induction xs generalizing i b with
  | nil =>
    have endIt := stop v.deref i tail
    unfold advance at endIt
    unfold encode_loop0
    rw [loop.eq_1]
    simp [encode_loop0.body, endIt, Mir.libraries]
  | cons x xs ih =>
    rw [size] at room
    rw [Fits] at fits
    obtain ⟨j, inc, _, more, rest, last⟩ := stepEnum v.deref i x xs tail
    unfold advance at more
    have whenLast : j = v.len ↔ xs = [] := by
      have he : v.len.val = v.deref.val.length := by simp [Vec.deref]
      rw [← last, ← he]
      exact ⟨UScalar.val_eq_of_eq, UScalar.eq_of_val_eq⟩
    obtain ⟨z, strideRun, zv⟩ := stride j v.len x xs whenLast fits.1
    obtain ⟨b1, r1, e1, l1⟩ := put16 b 1#u16 (by omega)
    let count := UScalar.cast .U16 x.versions.len
    obtain ⟨b2, r2, e2, l2⟩ := put16 b1 count (by omega)
    obtain ⟨b3, r3, e3, l3⟩ := returned (words [x.name, 16#u32, z] b2 (by simp; omega))
    change b3.val.length = b2.val.length + 12 at l3
    obtain ⟨b4, r4, e4, l4⟩ := returned (versions x.versions 0#usize x.versions.val b3
      (by simp [Vec.deref]) (by omega))
    obtain ⟨out, next, data⟩ := returned (ih j b4 rest fits.2 (by omega))
    simp [count] at r2
    simp [enumerate] at r4
    unfold encode_loop0 at next ⊢
    rw [loop.eq_1]
    simp [encode_loop0.body, more, lift, inc, strideRun, r1, r2, r3, r4,
      core.array.iter.IntoIter.into_iter, core.slice.Slice.iter,
      core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default, enumerate] at next ⊢
    rw [next]
    simp [data, e4, e3, e2, e1, zv, count, UScalar.cast_val_eq, Mir.libraries, Mir.header, library]

/-- Every non-final stride and the output vector must fit. The two count
fields can truncate, exactly as in the Rust casts. -/
theorem encodeExact (r : Requirements) (fit : Fits r.libraries.val)
    (room : size r.libraries.val ≤ Std.Usize.max) :
    r.encode ⦃ out => (bytes out.1, out.2.val) = Mir.encode (r.libraries.val.map library) ⦄ := by
  obtain ⟨out, run, data⟩ := returned (libraries r.libraries 0#usize r.libraries.val (Vec.new _)
    (by simp [Vec.deref]) fit (by simpa using room))
  simp [enumerate] at run
  simp [Requirements.encode, lift, core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, run, data, Mir.encode,
    UScalar.cast_val_eq, bytes]

#print axioms encodeExact
end Relr.Dynamic.Encode.Extracted
