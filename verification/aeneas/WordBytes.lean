import LeFields

/-! Instruction words laid out as little-endian bytes, and read back from them. -/
open Aeneas Aeneas.Std Result core.iter.adapters.flatten
open core.iter.traits.iterator core.iter.traits.collect alloc.vec
namespace WordBytes

/-- The bytes of instruction words, in order. -/
def bytes (ws : List Std.U32) : List Std.U8 := ws.flatMap fun w => (core.num.U32.to_le_bytes w).val

/-- The words that a processor fetches from bytes. -/
def words : List Std.U8 → List (BitVec 32)
  | a :: b :: c :: d :: rest => (d.bv ++ c.bv ++ b.bv ++ a.bv) :: words rest
  | _ => []

theorem bytes_length (ws : List Std.U32) : (bytes ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [bytes,List.flatMap_cons,List.length_append,List.length_cons] at *; rw [ih]; simp; omega

private theorem four (w : Std.U32) : (core.num.U32.to_le_bytes w).val =
    [⟨w.bv.extractLsb' 0 8⟩,⟨w.bv.extractLsb' 8 8⟩,⟨w.bv.extractLsb' 16 8⟩,⟨w.bv.extractLsb' 24 8⟩] := by
  have h : (core.num.U32.to_le_bytes w).val = w.bv.toLEBytes.map (@UScalar.mk .U8) := by simp [core.num.U32.to_le_bytes]
  rw [h]
  simp [BitVec.toLEBytes]
  refine ⟨?_,?_,?_,?_⟩ <;> (apply BitVec.eq_of_getLsbD_eq; intro k hk; interval_cases k <;> simp)

theorem words_bytes (ws : List Std.U32) : words (bytes ws) = ws.map (·.bv) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [bytes,List.flatMap_cons,four]
    simp only [List.cons_append,List.nil_append,words,List.map_cons]
    refine congrArg₂ _ ?_ ih
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [BitVec.getLsbD_append]
    interval_cases k <;> simp

variable (fn : core.ops.function.FnMut Unit Std.U32 (Array Std.U8 4#usize))

abbrev It := FlatMap (core.slice.iter.Iter Std.U32) (Array Std.U8 4#usize) Unit Std.U8 (core.array.iter.IntoIter Std.U8 4#usize)
abbrev it : Iterator It Std.U8 := IteratorFlatMap (IteratorSliceIter Std.U32) (IntoIteratorArray Std.U8 4#usize) fn

private theorem same (i j : It) (acc : List Std.U8) (h : (it fn).next i = (it fn).next j) :
    FromIteratorVec.iterToList (it fn) i acc = FromIteratorVec.iterToList (it fn) j acc := by
  rw [FromIteratorVec.iterToList.eq_1,FromIteratorVec.iterToList.eq_1 _ j,h]

private theorem inner (o : core.slice.iter.Iter Std.U32) (xs acc : List Std.U8) :
    FromIteratorVec.iterToList (it fn) ⟨some o,(),some ⟨xs⟩⟩ acc =
      FromIteratorVec.iterToList (it fn) ⟨some o,(),none⟩ (xs.reverse ++ acc) := by
  induction xs generalizing acc with
  | nil => exact same fn _ _ _ (FlatMap.skipEmpty (IteratorSliceIter _) (IntoIteratorArray _ _) fn _ _ ⟨[]⟩ ⟨[]⟩ rfl)
  | cons x xs ih =>
    have take : (it fn).next ⟨some o,(),some ⟨x :: xs⟩⟩ = ok (some x,⟨some o,(),some ⟨xs⟩⟩) :=
      FlatMap.yieldItem (IteratorSliceIter _) (IntoIteratorArray _ _) fn _ _ ⟨x :: xs⟩ ⟨xs⟩ x rfl
    rw [FromIteratorVec.iterToList.eq_1,take]
    simp only [bind_ok,uncurry]
    rw [ih]; simp

private theorem outer (call : ∀ w, fn.call_mut () w = ok (core.num.U32.to_le_bytes w,())) (s : Slice Std.U32) (n i : Nat)
    (left : s.val.length - i = n) (acc : List Std.U8) :
    FromIteratorVec.iterToList (it fn) ⟨some ⟨s,i⟩,(),none⟩ acc = ok (acc.reverse ++ bytes (s.val.drop i)) := by
  induction n generalizing i acc with
  | zero =>
    have stop : core.slice.iter.IteratorSliceIter.next ⟨s,i⟩ = ok (none,⟨s,i⟩) :=
      dite_eq_right (show ¬ i < s.val.length by omega)
    have fin : (it fn).next ⟨some ⟨s,i⟩,(),none⟩ = ok (none,⟨none,(),none⟩) := FlatMap.finish _ _ _ _ _ _ stop
    rw [FromIteratorVec.iterToList.eq_1,fin,List.drop_eq_nil_of_le (by omega)]
    simp [bytes]
  | succ n ih =>
    have lt : i < s.val.length := by omega
    have adv : core.slice.iter.IteratorSliceIter.next ⟨s,i⟩ = ok (some s.val[i],⟨s,i+1⟩) :=
      dite_eq_left (show i < s.val.length from lt)
    have go : (it fn).next ⟨some ⟨s,i⟩,(),none⟩ = (it fn).next ⟨some ⟨s,i+1⟩,(),some ⟨(core.num.U32.to_le_bytes s.val[i]).val⟩⟩ :=
      FlatMap.mapNext _ _ _ _ _ _ _ _ _ _ adv (call _) rfl
    rw [same fn _ _ _ go,inner,ih (i+1) (by omega),List.drop_eq_getElem_cons lt]
    simp only [bytes,List.flatMap_cons,List.reverse_append,List.reverse_reverse,List.append_assoc]

/-- Collecting the bytes of each word gives all of them in order. -/
theorem collected (call : ∀ w, fn.call_mut () w = ok (core.num.U32.to_le_bytes w,())) (s : Slice Std.U32)
    (room : 4 * s.val.length ≤ Std.Usize.max) :
    ∃ v, Iterator.collect.default (it fn) (FromIteratorVec Std.U8) ⟨some ⟨s,0⟩,(),none⟩ = ok v ∧ v.val = bytes s.val := by
  have small : (bytes s.val).length ≤ Std.Usize.max := by rw [bytes_length]; exact room
  refine ⟨Vec.from _ small,?_,Vec.from_val _ _⟩
  simp only [Iterator.collect.default,FromIteratorVec.from_iter,IntoIterator.Blanket.into_iter,bind_ok]
  rw [outer fn call s _ 0 rfl]
  simp only [bind_ok,List.reverse_nil,List.nil_append,List.drop_zero,small,↓reduceDIte]

/-- A half-open range of displacements holds the integers from its start up to its end. -/
theorem within (a b x : Std.I64) :
    core.ops.range.Range.contains core.cmp.PartialOrdI64 core.cmp.PartialOrdI64 core.cmp.PartialOrdI64 ⟨a,b⟩ x =
      ok (decide (a.val ≤ x.val ∧ x.val < b.val)) := by
  by_cases l : a.val ≤ x.val <;>
    simp [core.ops.range.Range.contains,core.cmp.impls.PartialOrdI64.le,core.cmp.impls.PartialOrdI64.lt,
      l]

/-- Four bytes joined as a processor joins them. -/
theorem joined (a b c d : Std.U8) :
    (core.num.U32.from_le_bytes (Array.make 4#usize [a,b,c,d])).bv = d.bv ++ c.bv ++ b.bv ++ a.bv := by
  have join (n : Nat) (x : BitVec n) (y : BitVec 8) : (x ++ y).toNat = x.toNat * 256 + y.toNat := by
    rw [BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt y.isLt,Nat.shiftLeft_eq]
  apply BitVec.eq_of_toNat_eq
  rw [join,join,join]
  change (core.num.U32.from_le_bytes _).val = _
  rw [Stub.word32]
  simp [Array.make,Stub.unsigned]
  omega

end WordBytes
