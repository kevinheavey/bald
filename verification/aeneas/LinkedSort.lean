import LayoutBinOrder
import ParLaws
import StoredOffsets

/-! The order of SHF_LINK_ORDER inputs in their output section: by the output section that they describe, then by the offset
there, then as in the input. If they describe several output sections, GNU ld goes by address, and so does the key (`key_address`). Inputs that describe nothing come first with GNU ld and last with LLD. -/
open Aeneas Aeneas.Std Result
open bald_layout_bin_order
namespace LinkedSort
open StoredOffsets (Id)

/-- The place of an input in the order of files and sections. -/
def place (s : Id) : Nat := UScalar.val (ty := .U32) s.file * 2^32 + UScalar.val (ty := .U32) s.section

/-- The key of the sort as one number. -/
def key (r : Linked) : Nat := ((r.last.toNat * 2^64 + r.rank.val) * 2^64 + r.offset.val) * 2^64 + place r.input

private theorem lex (a b c d m : Nat) (hc : c < m) (hd : d < m) :
    compare (a * m + c) (b * m + d) = (compare a b).then (compare c d) := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · rw [Nat.compare_eq_lt.mpr h,Nat.compare_eq_lt.mpr (by nlinarith [Nat.mul_le_mul_right m h])]; rfl
  · subst h; rw [Nat.compare_eq_eq.mpr rfl]
    rcases Nat.lt_trichotomy c d with h | h | h
    · rw [Nat.compare_eq_lt.mpr h,Nat.compare_eq_lt.mpr (by omega)]; rfl
    · subst h; simp
    · rw [Nat.compare_eq_gt.mpr h,Nat.compare_eq_gt.mpr (by omega)]; rfl
  · rw [Nat.compare_eq_gt.mpr h,Nat.compare_eq_gt.mpr (by nlinarith [Nat.mul_le_mul_right m h])]; rfl

theorem place_low (s : Id) : place s < 2^64 := by
  obtain ⟨f,s⟩ := s
  change Std.U32 at f s
  have a : f.val < 2^32 := by scalar_tac
  have b : s.val < 2^32 := by scalar_tac
  show f.val * 2^32 + s.val < 2^64
  omega

private theorem ids (a b : Id) : bald_input_types.InputSectionId.Insts.CoreCmpOrd.cmp a b = ok (compare (place a) (place b)) := by
  obtain ⟨f,s⟩ := a
  obtain ⟨g,t⟩ := b
  change Std.U32 at f s g t
  have order (x y : Std.U32) : core.cmp.impls.OrdU32.cmp x y = compare x.val y.val := rfl
  have e : compare (place ⟨f,s⟩) (place ⟨g,t⟩) = (compare f.val g.val).then (compare s.val t.val) :=
    lex _ _ _ _ (2^32) (by scalar_tac) (by scalar_tac)
  rw [e]
  simp only [bald_input_types.InputSectionId.Insts.CoreCmpOrd.cmp,bald_input_types.FileId.Insts.CoreCmpOrd.cmp,
    bald_input_types.SectionId.Insts.CoreCmpOrd.cmp,order,bind_ok]
  cases compare f.val g.val <;> rfl

private theorem pair {U T : Type} (first : core.cmp.Ord U) (second : core.cmp.Ord T) (x y : U × T) {a b : Ordering}
    (one : first.cmp x.1 y.1 = ok a) (two : second.cmp x.2 y.2 = ok b) : (Pair.Insts.CoreCmpOrd first second).cmp x y = ok (a.then b) := by
  show core.tuple.OrdPair.cmp first second x y = _
  unfold core.tuple.OrdPair.cmp
  simp only [one]
  cases a <;> simp [two,Ordering.then]

private theorem triple {V U T : Type} (first : core.cmp.Ord V) (second : core.cmp.Ord U) (third : core.cmp.Ord T) (x y : V × U × T)
    {a b c : Ordering} (one : first.cmp x.1 y.1 = ok a) (two : second.cmp x.2.1 y.2.1 = ok b) (three : third.cmp x.2.2 y.2.2 = ok c) :
    (TupleVUT.Insts.CoreCmpOrd first second third).cmp x y = ok (a.then (b.then c)) := by
  show core.tuple.OrdTriple.cmp first second third x y = _
  unfold core.tuple.OrdTriple.cmp core.tuple.OrdPair.cmp
  simp only [one]
  cases a <;> cases b <;> simp [two,three,Ordering.then]

/-- **The sort returns the same rows in the order of their keys.** -/
theorem sort_exact (par : bald_par.Par) (rows : Slice Linked) : ∃ out, sort_linked par rows = ok out ∧ out.val.Perm rows.val ∧
    out.val.Pairwise fun x y => key x ≤ key y := by
  unfold sort_linked bald_par.Par.sort_unstable_by_key
  have law (x y : Linked) : (bald_par.sort.keyed (TupleVUT.Insts.CoreCmpOrd Bool.Insts.CoreCmpOrd core.cmp.OrdU64
      (Pair.Insts.CoreCmpOrd core.cmp.OrdU64 bald_input_types.InputSectionId.Insts.CoreCmpOrd))
      sort_linked.closure.Insts.CoreOpsFunctionFnTupleShared2LinkedTupleBoolU64PairU64InputSectionId ()) x y = ok (compare (key x) (key y)) := by
    have flag (a b : Bool) : Bool.Insts.CoreCmpOrd.cmp a b = ok (compare a.toNat b.toNat) := by cases a <;> cases b <;> rfl
    have order (x y : Std.U64) : core.cmp.OrdU64.cmp x y = ok (compare x.val y.val) := rfl
    have e : compare (key x) (key y) = (((compare x.last.toNat y.last.toNat).then (compare x.rank.val y.rank.val)).then
        (compare x.offset.val y.offset.val)).then (compare (place x.input) (place y.input)) := by
      unfold key
      rw [lex _ _ _ _ (2^64) (place_low _) (place_low _),lex _ _ _ _ (2^64) (by scalar_tac) (by scalar_tac),
        lex _ _ _ _ (2^64) (by scalar_tac) (by scalar_tac)]
    rw [e]
    have three := triple Bool.Insts.CoreCmpOrd core.cmp.OrdU64 (Pair.Insts.CoreCmpOrd core.cmp.OrdU64
      bald_input_types.InputSectionId.Insts.CoreCmpOrd) (x.last,x.rank,x.offset,x.input) (y.last,y.rank,y.offset,y.input)
      (flag x.last y.last) (order x.rank y.rank) (pair core.cmp.OrdU64 bald_input_types.InputSectionId.Insts.CoreCmpOrd
        (x.offset,x.input) (y.offset,y.input) (order x.offset y.offset) (ids x.input y.input))
    have assoc : ∀ a b c d : Ordering, a.then (b.then (c.then d)) = ((a.then b).then c).then d := by
      intro a b c d; cases a <;> cases b <;> cases c <;> rfl
    rw [assoc] at three
    have call_ (r : Linked) : (sort_linked.closure.Insts.CoreOpsFunctionFnTupleShared2LinkedTupleBoolU64PairU64InputSectionId).call () r =
        ok (r.last,r.rank,r.offset,r.input) := rfl
    unfold bald_par.sort.keyed
    rw [call_,call_,bind_ok,bind_ok]
    exact three
  obtain ⟨out,run,same,sorted⟩ := ParLaws.unstable_ok (s := rows) (ParLaws.order_nat key fun x _ y _ => law x y)
  exact ⟨out,run,same,sorted.imp fun h => by simpa using h⟩

/-- Of two inputs that both describe something, or both nothing, the first has the smaller rank and offset. -/
theorem less {x y : Linked} (le : key x ≤ key y) (same : x.last = y.last) :
    x.rank.val < y.rank.val ∨ x.rank.val = y.rank.val ∧ x.offset.val ≤ y.offset.val := by
  have a := place_low x.input
  have b := place_low y.input
  have c : x.offset.val < 2^64 := by scalar_tac
  have d : y.offset.val < 2^64 := by scalar_tac
  unfold key at le
  rw [same] at le
  omega

/-- The key that `apply_link_order` gives an input when the records describe several output sections: with GNU ld, the address. -/
theorem key_address (x : Place) (offset : Std.U64) (fits : x.address.val + offset.val < 2^64) :
    ∃ k, Place.key x false offset = ok k ∧ k.1.val = x.address.val + offset.val ∧ k.2 = x.rank := by
  refine ⟨(core.num.U64.wrapping_add x.address offset,x.rank),by simp [Place.key,lift],?_,rfl⟩
  show (core.num.U64.wrapping_add x.address offset).val = _
  rw [core.num.U64.wrapping_add_val_eq,UScalar.size_def]
  exact Nat.mod_eq_of_lt fits

#print axioms key_address
#print axioms sort_exact
#print axioms less

end LinkedSort
