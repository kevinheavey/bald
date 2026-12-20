import HistoryRetired
import RelrOctets

/-! Zero fill needs no history. Retaining a nonzero gap requires
an eligible section family and a complete match at the same offset. -/
open Aeneas Aeneas.Std Result sections
namespace Evidence

def rodata : List Std.U8 := [46#u8,114#u8,111#u8,100#u8,97#u8,116#u8,97#u8]
def writable : List Std.U8 := [46#u8,100#u8,97#u8,116#u8,97#u8]

def Eligible (family : Octets) : Prop :=
  family.val = rodata ∨ family.val = writable

private theorem unequal {n : Std.Usize} (s : Octets) (a : Std.Array Std.U8 n) :
    core.cmp.impls.PartialEqShared.ne
      (Slice.Insts.CoreCmpPartialEqArray n core.cmp.PartialEqU8) s a =
      ok (decide (s.val ≠ a.val)) := by
  change core.array.equality.SliceArray.ne core.cmp.PartialEqU8 s a = _
  simp [core.array.equality.SliceArray.ne,Relr.Extracted.equalBytes]

def Supported (slot : data.Slot) (family s : Octets) (r : Span) : Prop :=
  Within s r ∧ (Cleared s r ∨
    Eligible family ∧ ∃ raw, slot = .Same raw ∧ Matches s raw r)

private theorem dataCheck (slot : data.Slot) (family s : Octets) (r : Span) :
    data.Slot.check slot family s r ⦃ result => result = .Ok () ↔ Supported slot family s r ⦄ := by
  simp only [data.Slot.check,data.Slot.check_range,core.ops.range.CloneRange.clone_usize,bind_ok]
  rcases get s r with ⟨hx,out⟩ | ⟨x,hx,bound,val⟩ <;> unfold readRange at hx
  · simp [hx,Supported,out,core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  simp only [hx,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,
    core.slice.Slice.iter,bind_ok]
  rw [core.slice.iter.IteratorSliceIter.all_eq _ () (fun b => decide (b = 0#u8)) (by intro b; rfl)]
  simp only [bind_ok,uncurry,List.drop_zero,List.all_eq_true,val,decide_eq_true_eq]
  split
  · rename_i clear
    exact (WP.spec_ok _).mpr (iff_of_true rfl ⟨bound,.inl clear⟩)
  rename_i dirty
  have nonzero : ¬Cleared s r := dirty
  simp only [unequal,bind_ok,decide_eq_true_eq,Array.make_val]
  have eligible : Eligible family ↔
      family.val = [46#u8,114#u8,111#u8,100#u8,97#u8,116#u8,97#u8] ∨
      family.val = [46#u8,100#u8,97#u8,116#u8,97#u8] := Iff.rfl
  cases slot with
  | NoHistory | Moved =>
    split_ifs <;> simp [Supported,nonzero]
  | Same raw =>
    have matchOld := previous s raw r x bound val
    unfold readRange at matchOld
    split_ifs
    · simp [Supported, *]
    all_goals
      apply WP.spec_bind matchOld
      intro opt eq
      rw [comparison]
      simp only [bind_ok]
      split <;> simp_all [Supported]

/-- X35. The production lookup and its user agree for every
predecessor list, including missing history and duplicate keys. -/
theorem inactive (current : Section) (old : Option (Slice Section))
    (family s : Octets) (r : Span) :
    (do let slot ← data.Slot.find current old; data.Slot.check slot family s r)
      ⦃ result => result = .Ok () ↔ Supported (priorSlot current old) family s r ⦄ := by
  apply WP.spec_bind (first _ _)
  rintro slot rfl
  exact dataCheck _ _ _ _

theorem retainedAt (current : Section) (old : Option (Slice Section))
    (family s : Octets) (r : Span) (i : Nat) (lo : r.start.val ≤ i) (hi : i < r.end.val)
    (accepted : (do let slot ← data.Slot.find current old; data.Slot.check slot family s r) =
      ok (.Ok ())) (nonzero : s.val[i]? ≠ some 0#u8) :
    Eligible family ∧ ∃ rows prior, old = some rows ∧ rows.val.find? (same current) = some prior ∧
      i < prior.data.val.length ∧ s.val[i]? = prior.data.val[i]? := by
  have proof := inactive current old family s r
  rw [accepted,WP.spec_ok] at proof
  obtain ⟨bound,clear | ⟨eligible,raw,slot,kept⟩⟩ := proof.mp rfl
  · exact (nonzero (clearedAt _ _ bound clear i lo hi)).elim
  cases old with
  | none => simp [priorSlot] at slot
  | some rows =>
    simp only [priorSlot] at slot
    cases eq : rows.val.find? (same current) with
    | none => simp [eq] at slot
    | some prior =>
      simp [eq] at slot
      subst raw
      exact ⟨eligible,rows,prior,rfl,eq,hi.trans_le kept.2.1.2,kept.2.2 i lo hi⟩

#print axioms inactive
#print axioms retainedAt
end Evidence
