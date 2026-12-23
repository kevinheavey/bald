import ElfReplaceIndex
import LinkClosureMir

open Aeneas Aeneas.Std Result bald_elf_replace_index
set_option linter.unusedSimpArgs false
namespace LinkClosure.Extracted

-- The high 64 bits select the run. The two low fields identify the source row.
abbrev Row := Std.U128

def hashPart (x : Row) : Std.U64 := UScalar.cast .U64 (⟨x.bv.ushiftRight 64⟩ : Row)
def tablePart (x : Row) : Std.U32 := UScalar.cast .U32 (⟨x.bv.ushiftRight 32⟩ : Row)
def globalPart (x : Row) : Std.U32 := UScalar.cast .U32 x
def row (x : Row) : Mir.Row := ((hashPart x).val, (tablePart x).val, (globalPart x).val)

private def packed (h : Std.U64) (t g : Std.U32) : Row :=
  ⟨(h.bv.setWidth 128 <<< 64) ||| (t.bv.setWidth 128 <<< 32) ||| g.bv.setWidth 128⟩

private theorem pack (h : Std.U64) (t g : Std.U32) : key h t g = ok (packed h t g) := by
  have s64 (x : Row) : x <<< 64#i32 = ok (⟨x.bv.shiftLeft 64⟩ : Row) := by
    change UScalar.shiftLeft_IScalar x 64#i32 = _
    rfl
  have s32 (x : Row) : x <<< 32#i32 = ok (⟨x.bv.shiftLeft 32⟩ : Row) := by
    change UScalar.shiftLeft_IScalar x 32#i32 = _
    rfl
  -- The shifts of a build without overflow checks.
  have w64 (x : Row) : Std.U128.wrapping_shl x (IScalar.hcast .U32 64#i32) = (⟨x.bv.shiftLeft 64⟩ : Row) := rfl
  have w32 (x : Row) : Std.U128.wrapping_shl x (IScalar.hcast .U32 32#i32) = (⟨x.bv.shiftLeft 32⟩ : Row) := rfl
  simp only [key, lift, bind_ok, s64, s32, w64, w32]
  rfl

private theorem fields (h : BitVec 64) (t g : BitVec 32) :
    let x := (h.setWidth 128 <<< 64) ||| (t.setWidth 128 <<< 32) ||| g.setWidth 128
    (x >>> 64).setWidth 64 = h ∧ (x >>> 32).setWidth 32 = t ∧ x.setWidth 32 = g := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> apply BitVec.eq_of_getElem_eq <;> intro i hi <;>
    simp [BitVec.getElem_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_eq_getElem, show i < 128 by omega]
  · simp [show 64 + i < 128 by omega, show ¬ 64 + i < 32 by omega,
      BitVec.getLsbD_of_ge t _ (show 32 ≤ 64 + i - 32 by omega),
      BitVec.getLsbD_of_ge g _ (show 32 ≤ 64 + i by omega), BitVec.getLsbD_eq_getElem hi]
  · simp [show 32 + i < 128 by omega, show 32 + i < 64 by omega, BitVec.getLsbD_eq_getElem hi]

/-- The production constructor preserves all fields, including both tie breakers. -/
theorem key_fields (h : Std.U64) (t g : Std.U32) :
    ∃ x, key h t g = ok x ∧ row x = (h.val, t.val, g.val) := by
  obtain ⟨hh, ht, hg⟩ := fields h.bv t.bv g.bv
  refine ⟨_, pack h t g, ?_⟩
  exact Prod.ext (congrArg BitVec.toNat hh)
    (Prod.ext (congrArg BitVec.toNat ht) (congrArg BitVec.toNat hg))

private theorem value (x : Row) :
    x.val = (row x).1 * 2^64 + (row x).2.1 * 2^32 + (row x).2.2 := by
  have bound : x.bv.toNat < 2^128 := x.bv.isLt
  change x.bv.toNat = ((x.bv >>> 64).setWidth 64).toNat * 2^64 + ((x.bv >>> 32).setWidth 32).toNat * 2^32 +
    (x.bv.setWidth 32).toNat
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

/-- Keys sort by hash, then table, then position, and distinct rows have distinct keys. -/
theorem key_order (h h' : Std.U64) (t g t' g' : Std.U32) :
    ∃ x y, key h t g = ok x ∧ key h' t' g' = ok y ∧
      (x < y ↔ h.val < h'.val ∨ h = h' ∧ (t.val < t'.val ∨ t = t' ∧ g.val < g'.val)) ∧
      (x = y ↔ h = h' ∧ t = t' ∧ g = g') := by
  obtain ⟨x,kx,rx⟩ := key_fields h t g
  obtain ⟨y,ky,ry⟩ := key_fields h' t' g'
  have vx := value x
  have vy := value y
  rw [rx] at vx
  rw [ry] at vy
  have bounds := And.intro t.hBounds (And.intro g.hBounds (And.intro t'.hBounds g'.hBounds))
  simp only [UScalarTy.numBits] at bounds
  refine ⟨x,y,kx,ky,?_,?_⟩
  · change x.val < y.val ↔ _
    simp only [UScalar.eq_equiv]
    dsimp only at vx vy
    omega
  · simp only [UScalar.eq_equiv]
    dsimp only at vx vy
    omega

private theorem high_lt (x : BitVec 128) (k : BitVec 64) :
    x < (k.setWidth 128 <<< 64) ↔ (x >>> 64).setWidth 64 < k := by
  have hk := k.isLt
  have top : (x >>> 64).toNat < 2 ^ 64 := BitVec.toNat_ushiftRight_lt x 64 (by decide)
  change x.toNat < (k.setWidth 128 <<< 64).toNat ↔ ((x >>> 64).setWidth 64).toNat < k.toNat
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt top, BitVec.toNat_ushiftRight,
    BitVec.toNat_shiftLeft, BitVec.toNat_setWidth_of_le (by decide), Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega), Nat.div_lt_iff_lt_mul (by decide)]

private theorem below (x : Row) (k : Std.U64) :
    x < packed k 0#u32 0#u32 ↔ (hashPart x).val < k.val := by
  have cmp := high_lt x.bv k.bv
  have lower : (packed k 0#u32 0#u32).bv = k.bv.setWidth 128 <<< 64 := by
    change (k.bv.setWidth 128 <<< 64 ||| (0 : BitVec 128) ||| (0 : BitVec 128)) = _
    simp
  change x.bv < (packed k 0#u32 0#u32).bv ↔ _
  rw [lower]
  exact cmp

private theorem boundary (xs : List Row) (k : Nat)
    (order : xs.Pairwise (fun x y => (hashPart x).val ≤ (hashPart y).val)) :
    ∃ cut, cut ≤ xs.length ∧ (∀ i (hi : i < xs.length), (hashPart xs[i]).val < k ↔ i < cut) ∧
      (xs.drop cut).map row = (xs.map row).dropWhile (fun x => decide (x.1 < k)) := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨le, tail⟩ := List.pairwise_cons.mp order
    by_cases h : (hashPart x).val < k
    · obtain ⟨n, hn, atn, drop⟩ := ih tail
      refine ⟨n+1, by simp [hn], ?_, ?_⟩
      · rintro (_|i) hi
        · simp [h]
        · simpa using atn i (by simpa using hi)
      · simpa [row, h] using drop
    · refine ⟨0, Nat.zero_le _, ?_, by simp [row, h]⟩
      rintro (_|i) hi
      · simp [h]
      · have hi' : i < xs.length := by simpa using hi
        have hh := le (xs[i]) (List.getElem_mem ..)
        simp only [List.getElem_cons_succ]
        omega

variable {T : Type} (read : core.convert.AsRef T (Slice Row))

abbrev Stream (T : Type) :=
  core.iter.adapters.map.Map
    (core.iter.adapters.take_while.TakeWhile (core.slice.iter.Iter Row)
      (matching.closure_1 T)) (matching.closure_2 T)

def advance : Stream T → Result (Option (Std.Usize × Std.Usize) × Stream T) :=
  core.iter.adapters.map.Map.next
    (core.iter.traits.iterator.IteratorTakeWhile
      (core.iter.traits.iterator.IteratorSliceIter Row)
      (matching.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2Shared1U128Bool read))
    (matching.closure_2.Insts.CoreOpsFunctionFnMutTupleShared1U128PairUsizeUsize read)

/-- Every call to next succeeds, including the final call returning None. -/
inductive Yields : Stream T → List (Nat × Nat) → Prop where
  | nil {s t} (last : advance read s = ok (none, t)) : Yields s []
  | cons {s t x y xs} (head : advance read s = ok (some (x, y), t))
      (tail : Yields t xs) : Yields s ((x.val, y.val) :: xs)

private def cursor (s : Slice Row) (i : Nat) (k : Std.U64) : Stream T :=
  ⟨⟨⟨s, i⟩, false, k⟩, ()⟩

private theorem widen (x : Std.U32) : (UScalar.cast .Usize x).val = x.val := by
  simp

private theorem consume (s : Slice Row) (k : Std.U64)
    (xs : List Row) (i : Nat) (remaining : s.val.drop i = xs) :
    Yields read (cursor s i k)
      (((xs.map row).takeWhile (fun x => decide (x.1 = k.val))).map
        (fun x => (x.2.1, x.2.2))) := by
  induction xs generalizing i with
  | nil =>
    have h : ¬ i < s.len := by
      have := congrArg List.length remaining
      simp at this
      change ¬ i < s.val.length
      omega
    have stop : core.slice.iter.IteratorSliceIter.next (T := Row) ⟨s, i⟩ =
        ok (none, ⟨s, i⟩) := by
      unfold core.slice.iter.IteratorSliceIter.next
      exact dite_eq_right h
    refine .nil (t := cursor s i k) ?_
    simp only [advance, cursor, core.iter.adapters.map.Map.next,
      core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.next,
      stop, Bool.false_eq_true, ↓reduceIte, bind_ok]
    simp
  | cons x xs ih =>
    have h : i < s.val.length := by
      have := congrArg List.length remaining
      simp only [List.length_drop, List.length_cons] at this
      omega
    have here : s.val[i] = x := by
      have hs := congrArg List.head? remaining
      simpa [List.getElem?_eq_getElem h] using hs
    have rest : s.val.drop (i+1) = xs := by
      rw [← List.drop_drop, remaining]
      rfl
    have take : core.slice.iter.IteratorSliceIter.next (T := Row) ⟨s, i⟩ =
        ok (some x, ⟨s, i+1⟩) := by
      unfold core.slice.iter.IteratorSliceIter.next
      rw [dite_eq_left (show i < s.len from h)]
      rw [← here]
      rfl
    have tick : advance read (cursor s i k) =
        (if hashPart x = k then
          ok (some (UScalar.cast .Usize (tablePart x), UScalar.cast .Usize (globalPart x)), cursor s (i+1) k)
        else ok (none, ⟨⟨⟨s, i+1⟩, true, k⟩, ()⟩)) := by
      simp only [advance, cursor, core.iter.adapters.map.Map.next,
        core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.next,
        take, Bool.false_eq_true, ↓reduceIte, bind_ok]
      have sh64 : x >>> 64#i32 = ok (⟨x.bv.ushiftRight 64⟩ : Row) := by
        change UScalar.shiftRight_IScalar x 64#i32 = _
        rfl
      have sh32 : x >>> 32#i32 = ok (⟨x.bv.ushiftRight 32⟩ : Row) := by
        change UScalar.shiftRight_IScalar x 32#i32 = _
        rfl
      have w64 : Std.U128.wrapping_shr x (IScalar.hcast .U32 64#i32) = (⟨x.bv.ushiftRight 64⟩ : Row) := rfl
      have w32 : Std.U128.wrapping_shr x (IScalar.hcast .U32 32#i32) = (⟨x.bv.ushiftRight 32⟩ : Row) := rfl
      have predicate :
          matching.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2Shared1U128Bool.call_mut read k x =
            ok (decide (hashPart x = k), k) := by
        simp only [matching.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2Shared1U128Bool.call_mut,
          sh64, w64, lift, bind_ok, hashPart]
        rfl
      have decode :
          matching.closure_2.Insts.CoreOpsFunctionFnMutTupleShared1U128PairUsizeUsize.call_mut read () x =
            ok ((UScalar.cast .Usize (tablePart x), UScalar.cast .Usize (globalPart x)), ()) := by
        simp only [matching.closure_2.Insts.CoreOpsFunctionFnMutTupleShared1U128PairUsizeUsize.call_mut,
          sh32, w32, lift, bind_ok, tablePart, globalPart]
      by_cases eq : hashPart x = k <;> simp [predicate, decode, eq]
    by_cases equal : (hashPart x).val = k.val
    · have he : hashPart x = k := UScalar.eq_of_val_eq equal
      simp only [List.map_cons, List.takeWhile_cons, row, equal, decide_true, ite_true]
      rw [← widen (tablePart x), ← widen (globalPart x)]
      refine .cons (x := UScalar.cast .Usize (tablePart x)) (y := UScalar.cast .Usize (globalPart x))
        (t := cursor s (i+1) k) ?_ (ih (i+1) rest)
      simpa only [ite_eq_left he] using tick
    · have ne : hashPart x ≠ k := fun e => equal (congrArg UScalar.val e)
      simp only [List.map_cons, List.takeWhile_cons, row, equal, decide_false, Bool.false_eq_true,
        ite_false, List.map_nil]
      refine .nil (t := ⟨⟨⟨s, i+1⟩, true, k⟩, ()⟩) ?_
      simpa only [ite_eq_right ne] using tick

theorem exact_matching (index : SortedIndex T) (k : Std.U64) (s : Slice Row)
    (view : read.as_ref index = ok s) (order : s.val.Pairwise (fun a b => (hashPart a).val ≤ (hashPart b).val)) :
    matching read index k ⦃ stream => Yields read stream (Mir.matching (s.val.map row) k.val) ⦄ := by
  obtain ⟨n, bound, cmp, suffix⟩ := boundary s.val k.val order
  unfold matching Mir.matching
  simp only [view, pack, bind_ok, ← suffix]
  refine WP.spec_bind (core.slice.Slice.partition_point.spec
    (matching.closure.Insts.CoreOpsFunctionFnMutTupleShared2U128Bool read)
    s (packed k 0#u32 0#u32) n bound ?_) ?_
  · intro i hi
    change ok (decide (s.val[i] < packed k 0#u32 0#u32), packed k 0#u32 0#u32) = _
    simp only [below, cmp i hi]
  · intro pos hp
    refine WP.spec_bind (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
      ⟨pos⟩ s (by change pos.val ≤ s.val.length; omega)) ?_
    intro rest info
    have drop : rest.val = s.val.drop n := info.1.trans (by rw [hp])
    simp only [core.slice.Slice.iter, bind_ok,
      core.iter.traits.iterator.Iterator.take_while.trait_default,
      core.iter.traits.iterator.Iterator.take_while.default,
      core.iter.traits.iterator.Iterator.map.default, WP.spec_ok]
    exact consume read rest k (s.val.drop n) 0 (by simpa using drop)

#print axioms key_fields
#print axioms key_order
#print axioms exact_matching

end LinkClosure.Extracted
