import PlanRun
import FieldHome

/-! **Where a section goes in the file.** The range that a worker gets is the section's place in its output section, as long as its bytes, and inside the file. -/
open Aeneas Aeneas.Std Result bald_pe_image_relocations
open ParseRun (tested)
open WriteRun (bound ok_inj)
namespace FieldPlace
-- Each step below is needed in only one of the two overflow modes.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
variable {σ : Type} [Foreign σ] [Calls σ]

theorem sum64 {a b c : Std.U64} (h : Std.U64.checked_add a b = some c) : c.val = a.val+b.val := by
  have spec := Std.U64.checked_add_bv_spec a b
  rw [h] at spec; exact spec.2.1

theorem sum {a b c : Std.Usize} (h : Std.Usize.checked_add a b = some c) : c.val = a.val+b.val := by
  have spec := Std.Usize.checked_add_bv_spec a b
  rw [h] at spec; exact spec.2.1

/-- The next step after `?` for an option. -/
theorem some_of {T A : Type} {c : Str} {o : Option T} {k : core.ops.control_flow.ControlFlow (core.result.Result Never anyhow.Error) T → Result (core.result.Result A anyhow.Error)} {a : A}
    (run : (do
      let r ← core.option.Option.Insts.AnyhowContextTNever.context (core.fmt.DisplayShared Str.Insts.CoreFmtDisplay) o c
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      k cf) = ok (.Ok a)) (stops : ∀ e, k (.Break (.Err e)) ≠ ok (.Ok a)) : ∃ x, o = some x ∧ k (.Continue x) = ok (.Ok a) := by
  obtain ⟨r,named,run1⟩ := bound run
  obtain ⟨cf,tried,run2⟩ := bound run1
  cases r with
  | Err e => cases ok_inj tried; exact absurd run2 (stops e)
  | Ok x => cases ok_inj tried; exact ⟨x,FieldRouted.left_ named _ rfl,run2⟩

theorem residual {A : Type} {e : anyhow.Error} {a : A} :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual A (core.convert.FromSame anyhow.Error) (.Err e) ≠ ok (.Ok a) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- The object and the section that a worker's name for a section stands for. -/
def Of (input : bald_pe_write_types.InputSectionRef) (oi si : Std.Usize) : Prop :=
  ∃ o s, bald_pe_write_types.InputSectionRef.impl.object input = ok o ∧ bald_pe_write_types.ObjectId.index o = ok oi ∧
    bald_pe_write_types.InputSectionRef.impl.section input = ok s ∧ bald_pe_write_types.InputSectionId.index s = ok si

private theorem back {x v : Std.Usize} {y : Std.U32} (small : x.val < 2^32) (is : y = UScalar.cast .U32 x) (run : v = UScalar.cast .Usize y) : v = x := by
  subst run is
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq,UScalar.cast_val_eq,show UScalarTy.U32.numBits = 32 from rfl,Nat.mod_eq_of_lt small]
  exact Nat.mod_eq_of_lt x.hBounds

omit [Foreign σ] [Calls σ] in
theorem named {oi si : Std.Usize} {input} (small : (oi ||| si).val < 2^32) (run : bald_pe_write_types.InputSectionRef.from_indices_unchecked oi si = ok input) : Of input oi si := by
  have a : oi.val ≤ (oi ||| si).val := by simpa using Nat.left_le_or
  have b : si.val ≤ (oi ||| si).val := by simpa using Nat.right_le_or
  -- With overflow checks they also test that the number fits.
  have object (x : Std.Usize) o (h : bald_pe_write_types.ObjectId.from_usize_unchecked x = ok o) : o = UScalar.cast .U32 x := by
    simp only [bald_pe_write_types.ObjectId.from_usize_unchecked,lift,massert,bind_ok] at h
    try split at h
    all_goals first | (simp at h; done) | (simp at h; exact h.symm)
  have part (x : Std.Usize) o (h : bald_pe_write_types.InputSectionId.from_usize_unchecked x = ok o) : o = UScalar.cast .U32 x := by
    simp only [bald_pe_write_types.InputSectionId.from_usize_unchecked,lift,massert,bind_ok] at h
    try split at h
    all_goals first | (simp at h; done) | (simp at h; exact h.symm)
  obtain ⟨o,h1,run1⟩ := bound run
  obtain ⟨s,h2,run2⟩ := bound run1
  cases ok_inj run2
  exact ⟨o,s,rfl,congrArg ok (back (by omega) (object _ _ h1) rfl),rfl,congrArg ok (back (by omega) (part _ _ h2) rfl)⟩

/-- The place of the part in the file and in memory, and its bytes. -/
structure Placed (p : bald_pe_write_prepare.Prepared) (object : bald_coff.CoffObject) (oi si : Std.Usize) (placement : bald_pe_write_plan.Placement) (len : Nat)
    (j : relocations.SectionJob) : Prop where
  out : ∃ sec, p.outsecs.val[placement.out.val]? = some sec ∧ sec.has_raw = true ∧ j.file.start.val = sec.file_off.val+placement.off.val ∧ j.rva.val = sec.rva.val+placement.off.val
  bytes : ∃ rows row data, bald_coff_index.section_headers.SectionHeaders.Insts.CoreOpsDerefDerefSliceSectionHeader.deref object.sections = ok rows ∧
    Slice.index_usize rows si = ok row ∧ bald_coff.CoffObject.section_data object row = ok data ∧ data.val ≠ [] ∧ j.file.end.val = j.file.start.val+data.val.length
  inside : j.file.end.val ≤ len
  /-- The worker reads the relocations of this section. -/
  named : Of j.input oi si
  stays : bald_pe_write_plan.Placement.dropped placement = ok false ∧ placement.folded = false

theorem job_placed {oi si len : Std.Usize} {object : bald_coff.CoffObject} {placement : bald_pe_write_plan.Placement} {p : bald_pe_write_prepare.Prepared} {j}
    (run : relocations.section_job oi si object placement p len = ok (.Ok (some j))) : Placed p object oi si placement len.val j := by
  unfold relocations.section_job at run
  obtain ⟨b,dropped,run1⟩ := bound run
  obtain ⟨_,run2⟩ | ⟨no,run2⟩ := tested run1
  · cases ok_inj run2
  obtain ⟨_,run3⟩ | ⟨stays,run3⟩ := tested run2
  · cases ok_inj run3
  obtain ⟨rows,h1,run4⟩ := bound run3
  obtain ⟨row,h2,run5⟩ := bound run4
  obtain ⟨data,h3,run6⟩ := bound run5
  obtain ⟨b1,h4,run7⟩ := bound run6
  obtain ⟨_,run8⟩ | ⟨full,run8⟩ := tested run7
  · cases ok_inj run8
  clear run run1 run2 run3 run4 run5 run6 run7
  obtain ⟨i,h5,run9⟩ := bound run8
  obtain ⟨o,h6,run10⟩ := bound run9
  obtain ⟨r,h7,run11⟩ := bound run10
  obtain ⟨cf,tried,run12⟩ := bound run11
  clear run8 run9 run10 run11
  cases r with
  | Err e => cases ok_inj tried; exact absurd run12 residual
  | Ok sec =>
  cases ok_inj tried
  obtain ⟨raw,run13⟩ | ⟨_,run13⟩ := tested run12
  swap
  · cases ok_inj run13
  obtain ⟨o1,sum1,run14⟩ := bound run13
  obtain ⟨start,rfl,run15⟩ := some_of run14 fun e => residual
  obtain ⟨conv,h8,run16⟩ := bound run15
  obtain ⟨r1,h9,run17⟩ := bound run16
  obtain ⟨cf,tried,run18⟩ := bound run17
  clear run12 run13 run14 run15 run16 run17
  cases conv with
  | Err e =>
    cases r1 with
    | Err e => cases ok_inj tried; exact absurd run18 residual
    | Ok _ => obtain ⟨_,_,h9⟩ := bound h9; cases ok_inj h9
  | Ok first =>
  cases ok_inj h9
  cases ok_inj tried
  have first_ : first.val = start.val := by
    obtain ⟨r,go,yes,no⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec start)
    cases ok_inj (go.symm.trans h8)
    by_cases small : start.val ≤ Std.Usize.max
    · obtain ⟨v,same,is⟩ := yes small; cases same; exact is
    · obtain ⟨e,same⟩ := no (by omega)
  obtain ⟨row1,h10,run19⟩ := bound run18
  cases ok_inj (h2.symm.trans h10)
  obtain ⟨data1,h11,run20⟩ := bound run19
  cases ok_inj (h3.symm.trans h11)
  obtain ⟨o2,sum2,run21⟩ := bound run20
  obtain ⟨last,rfl,run22⟩ := some_of run21 fun e => residual
  obtain ⟨_,run23⟩ | ⟨inside,run23⟩ := tested run22
  · obtain ⟨_,_,run24⟩ := bound run23
    obtain ⟨_,_,run25⟩ := bound run24
    obtain ⟨_,_,run26⟩ := bound run25
    obtain ⟨_,_,run27⟩ := bound run26
    obtain ⟨_,_,run28⟩ := bound run27
    obtain ⟨_,_,run29⟩ := bound run28
    obtain ⟨_,_,run30⟩ := bound run29
    obtain ⟨_,_,run31⟩ := bound run30
    obtain ⟨_,_,run32⟩ := bound run31
    cases ok_inj run32
  obtain ⟨o3,sum3,run24⟩ := bound run23
  obtain ⟨rva,rfl,run25⟩ := some_of run24 fun e => residual
  obtain ⟨_,both,run26⟩ := bound run25
  obtain ⟨_,most,run27⟩ := bound run26
  obtain ⟨_,run28⟩ | ⟨fits,run28⟩ := tested run27
  · obtain ⟨_,_,run29⟩ := bound run28
    obtain ⟨_,_,run30⟩ := bound run29
    cases ok_inj run30
  cases ok_inj both
  cases ok_inj most
  have small : (oi ||| si).val < 2^32 := by
    have : (UScalar.cast .Usize core.num.U32.MAX : Std.Usize).val ≤ core.num.U32.MAX.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_le _ _
    have top := core.num.U32.MAX.hBounds
    have : (oi ||| si).val ≤ (UScalar.cast .Usize core.num.U32.MAX : Std.Usize).val := Nat.le_of_not_lt fits
    rw [show UScalarTy.U32.numBits = 32 from rfl] at top
    omega
  obtain ⟨input,name_,run29⟩ := bound run28
  cases ok_inj run29
  clear run18 run19 run20 run21 run22 run23 run24 run25 run26 run27 run28
  have start_ := sum64 (ok_inj sum1)
  have rva_ := sum64 (ok_inj sum3)
  have last_ := sum (ok_inj sum2)
  refine ⟨⟨sec,?_,raw,first_.trans start_,rva_⟩,⟨rows,row,data,h1,h2,h3,?_,?_⟩,?_,?_,?_,by simpa using stays⟩
  · have at_ : i.val = placement.out.val := by
      cases ok_inj h5
      simp
    cases o with
    | none => cases ok_inj h7
    | some x =>
      cases ok_inj h7
      rw [← at_]
      simpa [core.slice.Slice.get,core.slice.index.Usize.get,alloc.vec.Vec.deref] using h6
  · intro none_
    apply full
    have := ok_inj h4
    rw [← this]
    simp [none_]
  · simpa using last_
  · simpa using inside
  · exact named small name_
  · cases b with
    | true => exact absurd rfl no
    | false => exact dropped

/-- **No other section is left out.** One without a job is dropped, folded, empty, or in an output section that has no bytes in the file. -/
theorem job_none {oi si len : Std.Usize} {object : bald_coff.CoffObject} {placement : bald_pe_write_plan.Placement} {p : bald_pe_write_prepare.Prepared}
    (run : relocations.section_job oi si object placement p len = ok (.Ok none)) :
    bald_pe_write_plan.Placement.dropped placement = ok true ∨ placement.folded = true ∨
    (∃ rows row data, bald_coff_index.section_headers.SectionHeaders.Insts.CoreOpsDerefDerefSliceSectionHeader.deref object.sections = ok rows ∧
      Slice.index_usize rows si = ok row ∧ bald_coff.CoffObject.section_data object row = ok data ∧ data.val = []) ∨
    ∃ sec, p.outsecs.val[placement.out.val]? = some sec ∧ sec.has_raw = false := by
  unfold relocations.section_job at run
  obtain ⟨b,dropped,run1⟩ := bound run
  obtain ⟨rfl,_⟩ | ⟨_,run2⟩ := tested run1
  · exact .inl dropped
  obtain ⟨folded,_⟩ | ⟨_,run3⟩ := tested run2
  · exact .inr (.inl folded)
  obtain ⟨rows,h1,run4⟩ := bound run3
  obtain ⟨row,h2,run5⟩ := bound run4
  obtain ⟨data,h3,run6⟩ := bound run5
  obtain ⟨b1,h4,run7⟩ := bound run6
  obtain ⟨rfl,_⟩ | ⟨_,run8⟩ := tested run7
  · refine .inr (.inr (.inl ⟨rows,row,data,h1,h2,h3,?_⟩))
    have := ok_inj h4
    simpa using this
  clear run run1 run2 run3 run4 run5 run6 run7
  obtain ⟨i,h5,run9⟩ := bound run8
  obtain ⟨o,h6,run10⟩ := bound run9
  obtain ⟨r,h7,run11⟩ := bound run10
  obtain ⟨cf,tried,run12⟩ := bound run11
  clear run8 run9 run10 run11
  cases r with
  | Err e => cases ok_inj tried; exact absurd run12 residual
  | Ok sec =>
  cases ok_inj tried
  obtain ⟨_,run13⟩ | ⟨raw,_⟩ := tested run12
  swap
  · refine .inr (.inr (.inr ⟨sec,?_,by simpa using raw⟩))
    have at_ : i.val = placement.out.val := by
      cases ok_inj h5
      simp
    cases o with
    | none => cases ok_inj h7
    | some x =>
      cases ok_inj h7
      rw [← at_]
      simpa [core.slice.Slice.get,core.slice.index.Usize.get,alloc.vec.Vec.deref] using h6
  -- From here on it has a job or fails.
  obtain ⟨o1,_,run14⟩ := bound run13
  obtain ⟨start,rfl,run15⟩ := some_of run14 fun e => residual
  obtain ⟨conv,h8,run16⟩ := bound run15
  obtain ⟨r1,h9,run17⟩ := bound run16
  obtain ⟨cf,tried,run18⟩ := bound run17
  clear run12 run13 run14 run15 run16 run17
  cases r1 with
  | Err e => cases ok_inj tried; exact absurd run18 residual
  | Ok first =>
  cases ok_inj tried
  obtain ⟨_,_,run19⟩ := bound run18
  obtain ⟨_,_,run20⟩ := bound run19
  obtain ⟨o2,_,run21⟩ := bound run20
  obtain ⟨last,rfl,run22⟩ := some_of run21 fun e => residual
  obtain ⟨_,run23⟩ | ⟨_,run23⟩ := tested run22
  · obtain ⟨_,_,run24⟩ := bound run23
    obtain ⟨_,_,run25⟩ := bound run24
    obtain ⟨_,_,run26⟩ := bound run25
    obtain ⟨_,_,run27⟩ := bound run26
    obtain ⟨_,_,run28⟩ := bound run27
    obtain ⟨_,_,run29⟩ := bound run28
    obtain ⟨_,_,run30⟩ := bound run29
    obtain ⟨_,_,run31⟩ := bound run30
    obtain ⟨_,_,run32⟩ := bound run31
    cases ok_inj run32
  obtain ⟨o3,_,run24⟩ := bound run23
  obtain ⟨rva,rfl,run25⟩ := some_of run24 fun e => residual
  obtain ⟨_,_,run26⟩ := bound run25
  obtain ⟨_,_,run27⟩ := bound run26
  obtain ⟨_,run28⟩ | ⟨_,run28⟩ := tested run27
  · obtain ⟨_,_,run29⟩ := bound run28
    obtain ⟨_,_,run30⟩ := bound run29
    cases ok_inj run30
  obtain ⟨_,_,run29⟩ := bound run28
  cases ok_inj run29

#print axioms job_placed
#print axioms job_none
end FieldPlace
