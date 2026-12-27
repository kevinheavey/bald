import DriverProviderTablesResolution
import DriverScanProgramsContext

/-! The first fixed GNU scan. Build the plan flags from the entire
transferred resolution. Use the existing enumerated jobs and the checked
FileCx constructor even when row extents outside the used slots are unknown. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverProviderTables
open DriverProviderPair
open bald_input_parse.DriverProductionCarry (Kept across)
attribute [local instance] scanEnv
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

variable {σ : Type} [bald_input_parse.Foreign σ] [ScanTypes σ]
attribute [local instance] producer
open DriverScanPrograms (Plan jobs newContext)
open DriverProductionFlags (collect policy collected)
open DriverScanSeeds (context)
open bald_reloc_scan_x86_64.bald_reloc_scan_loop (FileCx)

abbrev Setup (σ : Type) [bald_input_parse.Foreign σ] [ScanTypes σ] := Plan (Kept σ)

/-- The template's old flags play no role. Preserve failure and divergence. -/
def build (us : Population σ) (s : Setup σ) :=
  collect (policy (files us) (resolution s.res) s.template.options.publish_weak)
    0 (resolution s.res).globals.val

def prepare (us : Population σ) (s : Setup σ) : Result (Setup σ) :=
  do
    let bs ← build us s
    if fit : bs.length ≤ Std.Usize.max then
      ok {s with flags := Slice.from bs fit}
    else fail .panic

theorem prepared {us : Population σ} {s : Setup σ} {bs} (run : build us s = ok bs) :
    ∃ q, prepare us s = ok q ∧ q.res = s.res ∧ q.targets = s.targets ∧
      q.flags.val = bs ∧ build us q = ok q.flags.val := by
  have len := (collected (policy (files us) (resolution s.res)
    s.template.options.publish_weak) rfl 0 _ _ run).1
  have fit : bs.length ≤ Std.Usize.max := by
    rw [len]
    exact (resolution s.res).globals.property
  simp only [prepare,run,bind_ok,dite_eq_left fit]
  refine ⟨_,rfl,rfl,rfl,Slice.from_val ..,?_⟩
  simp only [Slice.from_val]
  exact run

variable {p : BaldStage.Program (Kept σ)} {us : Population σ} {s : Setup σ}

/-- Projections for the very job selected by enumerate. No out-of-range
default can supply the object, the row or the placement. -/
theorem indexed (same : p.files = us.val) {a : Nat} (lt : a < 2)
    (len : us.val.length = 2) (places : s.targets.val.length = 2)
    {ids} (row : s.res.file_globals.val[a]? = some ids) :
    let j := jobs p s a
    j.file.val = a ∧ j.options.files = objects us ∧
    j.options.files.val[j.file.val]? = some j.obj ∧ j.globals = ids ∧
    s.targets.val[a]? = some j.places := by
  have num : (jobs p s a).file.val = a := by
    change (BitVec.ofNat 32 a).toNat = a
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have fit : (p.files.map (·.file)).length ≤ Std.Usize.max := by
    rw [same,List.length_map]; exact us.property
  have fs : DriverScanPrograms.objects p = objects us := by
    simp only [DriverScanPrograms.objects,dite_eq_left fit,objects,across]
    congr 1
    simp [same]
  refine ⟨num,fs,?_,?_,?_⟩
  · change (DriverScanPrograms.objects p).val[(jobs p s a).file.val]? =
      some ((DriverScanPrograms.objects p).val[a]?.getD _)
    rw [num,fs,List.getElem?_eq_getElem (show a < (objects us).val.length by
      simpa [objects,across,len] using lt)]
    rfl
  · change (s.res.file_globals.val[(jobs p s a).file.val]?.getD _) = _
    rw [num,row]; rfl
  · change _ = some (s.targets.val[a]?.getD _)
    rw [List.getElem?_eq_getElem (show a < s.targets.val.length by omega)]
    rfl

/-- Actual translated FileId conversion at the caller ordinal. -/
theorem caller (p : BaldStage.Program (Kept σ)) (s : Setup σ) :
    bald_resolve_walk.bald_input_types.FileId.from_usize_unchecked 0#usize =
      ok (jobs p s 0).file := by
  have low : 0#usize ≤ UScalar.cast .Usize core.num.U32.MAX := by simp [U32.rMax]
  have cast : (UScalar.cast .U32 0#usize : Std.U32) = (jobs p s 0).file := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq]; simp; rfl
  have check := Straight.holds _ low
  clear low
  simp only [bald_resolve_walk.bald_input_types.FileId.from_usize_unchecked,lift,bind_ok, *]

/-- A local constructor law for a single present row. It also excludes
any different borrowed row, regardless of its contents at the PC32 slot. -/
theorem construct (t : DriverScanSeeds.Inputs (Kept σ))
    (row : t.common.resolution.file_globals.val[t.file.val]? = some t.globals) :
    newContext (context t).common t.file t.obj = ok (context t) := by
  have inside := (List.getElem?_eq_some_iff.mp row).1
  have eq : (UScalar.cast .Usize t.file : Std.Usize).val = t.file.val := by
    rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt]
    have fits := t.common.resolution.file_globals.property
    scalar_tac
  have lt : (UScalar.cast .Usize t.file : Std.Usize).val <
      t.common.resolution.file_globals.val.length := eq.symm ▸ inside
  obtain ⟨v,read,val⟩ := Straight.result
    (alloc.vec.Vec.index_usize_spec t.common.resolution.file_globals _ lt)
  have same : v = t.globals := by
    rw [val]
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem lt,eq]
    exact row
  unfold newContext
  simp only [bald_reloc_scan_x86_64.bald_input_types.FileId.index,bind_ok]
  change (do
    let r ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _)
      t.common.resolution.file_globals (UScalar.cast .Usize t.file)
    ok (⟨(context t).common,t.file,t.obj,r,t.common.global_flags,t.common.shared,
      (context t).has_ifuncs⟩ : FileCx (σ := Kept σ))) = _
  rw [alloc.vec.Vec.index_slice_index,read,same]
  simp only [bind_tc_ok]
  rfl

#print axioms construct
#print axioms prepared
#print axioms indexed
#print axioms caller
end LinkReference.Equivalence.DriverProviderTables
