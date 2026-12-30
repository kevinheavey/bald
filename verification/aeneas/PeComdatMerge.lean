import PeComdatSelect
import PartialLoop
import PeLinkResolve

/-! Which of two copies of a COMDAT group stays (`merge_comdat`), against the rule of the Lean linker (`Claim.join`). -/
open Aeneas Aeneas.Std Result PartialLoop bald_pe_comdat_select
namespace PeComdatRust
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The Lean linker has no name for the rule of AutoRTFM, which is `any` by the time that copies are compared. -/
def ruleOf : bald_pe_comdat.LeaderSelection → PeLink.Selection
  | .NoDuplicates => .noDuplicates
  | .Any | .AutoRtfmAny => .any
  | .SameSize => .sameSize
  | .ExactMatch => .exactMatch
  | .Largest => .largest
  | .Newest => .newest

/-- The length that the assembler notes for a section. -/
def noted (o : bald_coff.CoffObject) (n : Std.Usize) : Result (Option Std.U32) :=
  merge_comdat.closure.Insts.CoreOpsFunctionFnPairShared4CoffObjectUsizeOptionU32.call () (o, n)

/-- What the Lean linker knows of a copy is what Bald finds in its object. `text` is any way to read bytes. -/
structure Copied (objects : Slice bald_coff.CoffObject) (text : Slice Std.U8 → ByteArray) (r : bald_pe_write_types.InputSectionRef)
    (data : ByteArray) (size length : Nat) : Prop where
  found : ∀ (i n : Std.Usize) o hs h, bald_pe_write_types.ObjectId.index r.object = ok i → bald_pe_write_types.InputSectionId.index r.section = ok n →
    objects.val[i.val]? = some o → bald_coff_index.section_headers.SectionHeaders.Insts.CoreOpsDerefDerefSliceSectionHeader.deref o.sections = ok hs →
    hs.val[n.val]? = some h → h.size_of_raw_data.val = size ∧ (∀ b, bald_coff.CoffObject.section_data o h = ok b → text b = data) ∧
      ∀ l, noted o n = ok (some l) → l.val = length

deriving instance DecidableEq for bald_pe_comdat.LeaderSelection

theorem same_rule (a b : bald_pe_comdat.LeaderSelection) : bald_pe_comdat.LeaderSelection.Insts.CoreCmpPartialEqLeaderSelection.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> rfl
theorem other_rule (a b : bald_pe_comdat.LeaderSelection) :
    core.cmp.PartialEq.ne.default bald_pe_comdat.LeaderSelection.Insts.CoreCmpPartialEqLeaderSelection.eq a b = ok (decide (a ≠ b)) := by
  unfold core.cmp.PartialEq.ne.default
  rw [same_rule]
  simp
theorem other_text (a b : Slice Std.U8) : core.cmp.PartialEq.ne.default (core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8) a b = ok (decide (a ≠ b)) := by
  unfold core.cmp.PartialEq.ne.default
  rw [core.slice.cmp.PartialEqSlice.eq_u8]
  have : (a.val.map UScalar.val == b.val.map UScalar.val) = decide (a = b) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, (List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h)).eq_iff]
    exact ⟨Slice.ext _ _, fun h => h ▸ rfl⟩
  simp [this]

theorem at_ {T : Type} {s : Slice T} {i : Std.Usize} {x : T} (ran : Slice.index_usize s i = ok x) : s.val[i.val]? = some x := by
  unfold Slice.index_usize at ran
  split at ran
  · simp at ran
  · rename_i y there
    exact there.trans (congrArg some (ok_injective ran))

/-- Both sections have the same length noted. -/
theorem both_noted {co : bald_coff.CoffObject} {objects : Slice bald_coff.CoffObject} {oi si sj : Std.Usize} {co1 : bald_coff.CoffObject} (there : Slice.index_usize objects oi = ok co1)
    {o : Option Std.U32} (new : noted co sj = ok o)
    (h : core.option.Option.is_some_and merge_comdat.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool o ((), objects, oi, si) = ok true) :
    ∃ x : Std.U32, noted co sj = ok (some x) ∧ noted co1 si = ok (some x) := by
  match o with
  | none => simp [core.option.Option.is_some_and] at h
  | some x =>
    refine ⟨x, new, ?_⟩
    simp only [core.option.Option.is_some_and, merge_comdat.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool, merge_comdat.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once,
      there, uncurry, bind_tc_ok] at h
    obtain ⟨_, same, h⟩ := bound h
    cases ok_injective same
    obtain ⟨y, old, h⟩ := bound h
    refine (show noted co1 si = ok y from old).trans (congrArg ok ?_)
    match y with
    | none => simp [core.option.PartialEqOption.eq] at h
    | some y => simpa [core.option.PartialEqOption.eq, core.cmp.PartialEqU32, liftFun2, UScalar.eq_equiv] using h

/-- The copy that stays, and the claim about it. `t` is the newcomer's rule. -/
def Stays (rule : PeLink.WeakRule) («name» : String) (old new w : ComdatWinner) (a b : ByteArray) (n m k l : Nat) : Prop :=
  ∃ c, PeLink.Claim.join rule «name» (.comdat (ruleOf old.selection) a n k) (.comdat (ruleOf new.selection) b m l) = .ok (c,
      if c then .comdat (ruleOf w.selection) b m l else .comdat (ruleOf w.selection) a n k) ∧
    if c then w.input = new.input else w = old

set_option maxHeartbeats 4000000 in
theorem merge_ok {rule : PeLink.WeakRule} {mingw : Bool} (lld : rule ≠ .first) (gnu : mingw = true → rule = .defined) («name» : String)
    {objects info} {old new w : ComdatWinner} {text} {a b : ByteArray} {n m k l : Nat} (one : Copied objects text old.input a n k)
    (two : Copied objects text new.input b m l) (plain : old.selection ≠ .AutoRtfmAny ∧ new.selection ≠ .AutoRtfmAny)
    (rules : old.selection ≠ .Newest)
    (run : merge_comdat old new objects info mingw false = ok (.Ok (), w)) : Stays rule «name» old new w a b n m k l := by
  obtain ⟨i, s, a1, a2⟩ := old
  obtain ⟨j, t, b1, b2⟩ := new
  dsimp only at one two plain rules
  have first : (rule == .first) = false := by cases rule <;> simp_all
  by_cases any_ : s = .Any ∧ t = .Any
  · obtain ⟨rfl, rfl⟩ := any_
    have : merge_comdat ⟨i, .Any, a1, a2⟩ ⟨j, .Any, b1, b2⟩ objects info mingw false = ok (.Ok (), ⟨i, .Any, a1, a2⟩) := by
      unfold merge_comdat; simp [same_rule]
    cases ok_injective (this.symm.trans run)
    exact ⟨false, by simp [PeLink.Claim.join, ruleOf, first], rfl⟩
  cases s <;> cases t <;> first | exact absurd ⟨rfl, rfl⟩ any_ | exact absurd rfl plain.1 | exact absurd rfl plain.2 | exact absurd rfl rules | skip
  all_goals
    unfold merge_comdat at run
    simp only [same_rule, core.cmp.PartialEq.ne.trait_default, bald_pe_comdat.LeaderSelection.Insts.CoreCmpPartialEqLeaderSelection, bind_tc_ok, reduceCtorEq,
      decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true, bald_pe_write_types.InputSectionRef.impl.object, bald_pe_write_types.InputSectionRef.impl.section] at run
    simp [other_rule, other_text] at run
  all_goals
    obtain ⟨oj, hoj, run⟩ := bound run
    obtain ⟨co, hco, run⟩ := bound run
    obtain ⟨sj, hsj, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨v, _, run⟩ := bound run
    obtain ⟨r, _, run⟩ := bound run
    rcases r with _ | r
    · simp at run
    cases r <;> first | (simp at run; done) | skip
    obtain ⟨oi, hoi, run⟩ := bound run
    obtain ⟨si, hsi, run⟩ := bound run
    obtain ⟨co1, hco1, run⟩ := bound run
    obtain ⟨hs1, hd1, run⟩ := bound run
    obtain ⟨before, hb, run⟩ := bound run
    obtain ⟨hs2, hd2, run⟩ := bound run
    obtain ⟨after, ha, run⟩ := bound run
    obtain ⟨sizes, texts, lengths⟩ := one.found oi si co1 hs1 before hoi hsi (at_ hco1) hd1 (at_ hb)
    obtain ⟨sizes', texts', lengths'⟩ := two.found oj sj co hs2 after hoj hsj (at_ hco) hd2 (at_ ha)
    try rw [sizes, sizes'] at run
    -- What ends in an error is over.
    try (iterate 40 (try obtain ⟨_, _, run⟩ := bound run)
         cases ok_injective run
         done)
  -- Copies that may differ in size, if the assembler noted the same length.
  case neg.Any.SameSize.some.Leader | neg.SameSize.Any.some.Leader | neg.SameSize.SameSize.some.Leader =>
    all_goals
      cases mingw with
      | false =>
        simp at run
        try split at run
        all_goals first
          | (rename_i sizes
             cases ok_injective run
             exact ⟨false, by simp [PeLink.Claim.join, ruleOf, first, sizes], rfl⟩)
          | (iterate 40 (try obtain ⟨_, _, run⟩ := bound run)
             cases ok_injective run)
      | true =>
        cases gnu rfl
        simp at run
        split at run
        · rename_i sizes
          cases ok_injective run
          exact ⟨false, by simp [PeLink.Claim.join, ruleOf, first, sizes], rfl⟩
        · obtain ⟨o, new_, run⟩ := bound run
          obtain ⟨b, both, run⟩ := bound run
          cases b with
          | true =>
            cases ok_injective run
            obtain ⟨x, there, there'⟩ := both_noted hco1 new_ both
            have : k = l := (lengths _ there').symm.trans (lengths' _ there)
            exact ⟨false, by simp [PeLink.Claim.join, ruleOf, first, this], rfl⟩
          | false =>
            simp only [Bool.false_eq_true, ite_false] at run
            iterate 40 (try obtain ⟨_, _, run⟩ := bound run)
            cases ok_injective run
  case neg.ExactMatch.ExactMatch.some.Leader =>
    split at run
    · rename_i sizes
      obtain ⟨b1', new_, run⟩ := bound run
      obtain ⟨a1', old_, run⟩ := bound run
      split at run
      · rename_i texts_
        cases ok_injective run
        have : a = b := by rw [← texts _ old_, ← texts' _ new_, texts_]
        exact ⟨false, by simp [PeLink.Claim.join, ruleOf, first, sizes, this], rfl⟩
      · iterate 40 (try obtain ⟨_, _, run⟩ := bound run)
        cases ok_injective run
    · iterate 40 (try obtain ⟨_, _, run⟩ := bound run)
      cases ok_injective run
  all_goals
    split at run
    · rename_i more
      cases ok_injective run
      exact ⟨true, by simp [PeLink.Claim.join, ruleOf, first, more], rfl⟩
    · rename_i more
      cases ok_injective run
      exact ⟨false, by simp [PeLink.Claim.join, ruleOf, first, more], rfl⟩
#print axioms merge_ok

end PeComdatRust
