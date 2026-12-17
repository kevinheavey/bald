import RelrWire

/-! Both RELA writers use iter().flat_map(encode).collect(). Consume each
array before advancing the source slice and retain the exact byte order. -/
open Aeneas Aeneas.Std Result ControlFlow bald_elf_relr
namespace Relr.Extracted.Residual
open decode Edit alloc.vec core.iter.adapters.flatten core.iter.traits.iterator

private abbrev State := FlatMap (core.slice.iter.Iter Rela) (Std.Array Std.U8 24#usize)
  Unit Std.U8 (core.array.iter.IntoIter Std.U8 24#usize)
private abbrev it := FlatMap.Insts.CoreIterTraitsIteratorIterator
  (IteratorSliceIter Rela) (Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter Std.U8 24#usize)
  serialize_rows.closure.Insts.CoreOpsFunctionFnMutTupleShared1RelaArrayU824

private def start (s : Slice Rela) (i : Nat) : State := ⟨⟨s, i⟩, (), none⟩
private def inner (s : Slice Rela) (i : Nat) (bs : List Std.U8) : State :=
  ⟨⟨s, i⟩, (), some ⟨bs⟩⟩

private theorem drain (s : Slice Rela) (i : Nat) (bs acc : List Std.U8) :
    FromIteratorVec.iterToList it (inner s i bs) acc =
      FromIteratorVec.iterToList it (start s i) (bs.reverse ++ acc) := by
  induction bs generalizing acc with
  | nil =>
    have empty : it.next (inner s i []) = it.next (start s i) := by
      simp only [FlatMap.Insts.CoreIterTraitsIteratorIterator.next]
      rw [loop.eq_1]
      simp [inner, core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, start]
    simp only [List.reverse_nil, List.nil_append]
    rw [FromIteratorVec.iterToList.eq_1, empty, ← FromIteratorVec.iterToList.eq_1]
  | cons b bs ih =>
    have next : it.next (inner s i (b::bs)) = ok (some b, inner s i bs) := by
      simp only [FlatMap.Insts.CoreIterTraitsIteratorIterator.next]
      rw [loop.eq_1]
      simp [inner, core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next]
    rw [FromIteratorVec.iterToList.eq_1, next, bind_ok]
    simpa using ih (b::acc)

private theorem serialize (s : Slice Rela) (i : Nat) (rs : List Rela)
    (tail : s.val.drop i = rs) (acc : List Std.U8) :
    FromIteratorVec.iterToList it (start s i) acc ⦃ out =>
      out.map UScalar.val = acc.reverse.map UScalar.val ++ rs.flatMap wire ⦄ := by
  induction rs generalizing i acc with
  | nil =>
    have stop : it.next (start s i) = ok (none, start s i) := by
      have endPos : s.val.length ≤ i := by simpa using tail
      simp only [FlatMap.Insts.CoreIterTraitsIteratorIterator.next]
      rw [loop.eq_1]
      simp [start, core.slice.iter.IteratorSliceIter.next, Nat.not_lt.mpr endPos]
    rw [FromIteratorVec.iterToList.eq_1, stop, bind_ok]
    simp
  | cons r rs ih =>
    obtain ⟨a, enc, raw⟩ := returned (encodeRow r)
    have lt : i < s.val.length := by
      have h := congrArg List.length tail
      simp at h
      omega
    have atRow : s.val[i] = r := by
      have h : s.val[i]? = some r := by rw [← List.head?_drop, tail]; rfl
      simpa [lt] using h
    have next : it.next (start s i) = it.next (inner s (i+1) a.val) := by
      simp only [FlatMap.Insts.CoreIterTraitsIteratorIterator.next]
      rw [loop.eq_1]
      simp [start, inner, core.slice.iter.IteratorSliceIter.next, lt, atRow,
        serialize_rows.closure.Insts.CoreOpsFunctionFnMutTupleShared1RelaArrayU824.call_mut,
        Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter, enc]
    rw [FromIteratorVec.iterToList.eq_1, next, ← FromIteratorVec.iterToList.eq_1, drain]
    have rest : s.val.drop (i+1) = rs := by rw [← List.drop_drop, tail]; rfl
    simpa [raw] using ih (i+1) rest (a.val.reverse ++ acc)

theorem wireSize (xs : List Rela) : (xs.flatMap wire).length = xs.length * 24 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, ih, List.length_cons]
    have h : (wire x).length = 24 := by simp [wire, octets]
    omega

theorem serializeEq (s : Slice Rela) (room : s.val.length * 24 ≤ Std.Usize.max) :
    serialize_rows s ⦃ out => Edit.bytes out = s.val.flatMap wire ⦄ := by
  obtain ⟨bs, run, eq⟩ := returned (serialize s 0 s.val (by simp) [])
  simp at eq
  have len := congrArg List.length eq
  rw [List.length_map, wireSize] at len
  simp only [serialize_rows, core.slice.Slice.iter, bind_ok, Iterator.flat_map.default,
    Iterator.collect.default, FromIteratorVec.from_iter, core.iter.traits.collect.IntoIterator.Blanket.into_iter]
  unfold start at run
  rw [run, bind_ok, dite_eq_left (by omega)]
  simp [Edit.bytes, eq]

#print axioms serializeEq
end Relr.Extracted.Residual
