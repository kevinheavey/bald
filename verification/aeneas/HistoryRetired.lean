import HistorySections

/-! A fresh zero gap resets every position. Otherwise both sections
must occur in the preceding file, with exactly the same names, file
and virtual addresses, kinds and flags. -/
open Aeneas Aeneas.Std Result sections
namespace Evidence

def Cleared (s : Octets) (r : Span) : Prop :=
  Zero (s.val.slice r.start.val r.end.val)

theorem clearedAt (s : Octets) (r : Span) (ok : Within s r)
    (clear : Cleared s r) (i : Nat) (lo : r.start.val ≤ i) (hi : i < r.end.val) :
    s.val[i]? = some 0#u8 := by
  have room := ok.2
  have get := List.getElem?_slice r.start.val r.end.val (i - r.start.val) s.val (by omega)
  rw [Nat.add_sub_of_le lo] at get
  rw [← get,List.getElem?_eq_getElem (by rw [List.slice_length]; omega)]
  exact congrArg some (clear _ (List.getElem_mem _))

theorem comparison (old : Option Octets) (now : Octets) :
    core.option.PartialEqOption.eq (core.cmp.PartialEqShared
      (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8)) old (some now) =
      ok (decide (old.map Slice.val = some now.val)) := compared _ _

theorem previous (s t : Octets) (r : Span) (x : Octets)
    (within : Within s r) (value : x.val = s.val.slice r.start.val r.end.val) :
    readRange t r ⦃ opt => opt.map Slice.val = some x.val ↔ Matches s t r ⦄ := by
  rcases get t r with ⟨miss,out⟩|⟨y,hit,bound,val⟩
  · simp [miss,Matches,out]
  · simpa [hit] using sameRange s t r x y within bound value val

private theorem index (s : Octets) (r : Span) (valid : Within s r) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s r
      ⦃ x => x.val = s.val.slice r.start.val r.end.val ⦄ := by
  change core.slice.index.SliceIndexRangeUsizeSlice.index r s ⦃ _ ⦄
  unfold core.slice.index.SliceIndexRangeUsizeSlice.index
  split
  · simp
  · rename_i bad
    exact (bad (by simpa [Within] using valid)).elim

abbrev Earlier := Option (Slice Section × Octets)

def Retired (header frame : Section) (s : Octets) (r : Span) (old : Earlier) : Prop :=
  Cleared s r ∨ ∃ rows raw, old = some (rows,raw) ∧
    Matches s raw r ∧ Present header rows ∧ Present frame rows

/-- X34 on any valid gap and any number of preceding sections.
This includes a zero byte inside an otherwise nonzero gap. -/
theorem explained (header frame : Section) (s : Octets) (r : Span)
    (old : Earlier) (valid : Within s r) :
    unwind.explained header frame s r old ⦃ b => b ↔ Retired header frame s r old ⦄ := by
  simp only [unwind.explained,core.ops.range.CloneRange.clone_usize,bind_ok]
  apply WP.spec_bind (index _ _ valid)
  intro x val
  simp only [core.slice.Slice.iter,bind_ok]
  rw [core.slice.iter.IteratorSliceIter.all_eq _ () (fun b => decide (b = 0#u8)) (by intro b; rfl)]
  simp only [bind_ok,uncurry,List.drop_zero,List.all_eq_true,val,decide_eq_true_eq]
  split
  · rename_i zero
    exact (WP.spec_ok _).mpr (iff_of_true rfl (.inl zero))
  rename_i dirty
  have nonzero : ¬Cleared s r := dirty
  cases old with
  | none => simp [Retired,nonzero]
  | some pair =>
    rcases pair with ⟨rows,raw⟩
    apply WP.spec_bind (previous _ raw _ x valid val)
    intro opt eq
    simp only [comparison,bind_ok,decide_eq_true_eq,eq]
    split
    · rename_i copied
      have kept := eq.mp (of_decide_eq_true copied)
      apply WP.spec_bind (seen _ _)
      rintro (_|_) first
      · simp at first
        simp [Retired,nonzero,first]
      · simp at first
        simpa [Retired,nonzero,kept,first] using seen frame rows
    · rename_i stale
      have changed : ¬Matches s raw r := fun h => stale (decide_eq_true (eq.mpr h))
      simp [Retired,nonzero,changed]

theorem retiredOrigin (header frame : Section) (s : Octets) (r : Span)
    (old : Earlier) (valid : Within s r)
    (accepted : unwind.explained header frame s r old = ok true)
    (i : Nat) (lo : r.start.val ≤ i) (hi : i < r.end.val) :
    s.val[i]? = some 0#u8 ∨
    ∃ rows raw, old = some (rows,raw) ∧ Present header rows ∧ Present frame rows ∧
      s.val[i]? = raw.val[i]? := by
  have spec := explained header frame s r old valid
  rw [accepted,WP.spec_ok] at spec
  rcases spec.mp rfl with zero | ⟨rows,raw,prior,compare,head,body⟩
  · exact .inl (clearedAt s r valid zero i lo hi)
  · exact .inr ⟨rows,raw,prior,head,body,compare.2.2 i lo hi⟩

#print axioms explained
#print axioms retiredOrigin
end Evidence
