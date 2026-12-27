import DriverScanProgramsJobs
import ResolveWalk

/-! Use the translated FileId conversion from resolve-walk and FileId.index
and FileCx.global from the scanner. FileCx::new is absent from the catalog.
Its body below is the pinned extra translation in both modes, with the
declaration renamed and types resolved in the scanner catalog. -/
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64
open bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports
namespace LinkReference.Equivalence.DriverScanPrograms
open DriverScanSeeds bald_reloc_scan_x86_64.bald_reloc_scan_loop

variable {σ : Type} [Foreign σ]

def newContext
  (common : bald_reloc_scan.ScanCommonInputs) (file : bald_input_types.FileId)
  (obj : bald_input_types.ObjectFile) :
  Result FileCx
  := do
  let i ← bald_input_types.FileId.index file
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Slice
      bald_input_types.GlobalId)) common.resolution.file_globals i
  ok
    {
      common,
      file,
      obj,
      globals := s,
      global_flags := common.global_flags,
      shared := common.shared,
      has_ifuncs := common.has_ifuncs
    }

variable {p : BaldStage.Program σ} {s : Plan σ}

theorem fileId (c : Columns p s) (i : Std.Usize) (lt : i.val < p.files.length) :
    bald_resolve_walk.bald_input_types.FileId.from_usize_unchecked i = ok (jobs p s i.val).file := by
  have small := lt.trans_le c.small
  have low : i ≤ UScalar.cast .Usize core.num.U32.MAX := by
    simp [U32.rMax]
    omega
  have cast : (UScalar.cast .U32 i : Std.U32) = (jobs p s i.val).file := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq,(indexed c i.val lt).1]
    exact Nat.mod_eq_of_lt small
  have check := Straight.holds _ low
  clear low
  simp only [bald_resolve_walk.bald_input_types.FileId.from_usize_unchecked,lift,bind_ok, *]

theorem constructed (c : Columns p s) (i : Nat) (lt : i < p.files.length) :
    let j := jobs p s i
    newContext (context j).common j.file j.obj = ok (context j) := by
  let j := jobs p s i
  have id := (indexed c i lt).1
  have at_ := (indexed c i lt).2.2.2.1
  have eq : (UScalar.cast .Usize j.file : Std.Usize).val = i := by
    rw [UScalar.cast_val_eq,id,Nat.mod_eq_of_lt]
    have fits := s.targets.property
    rw [c.placements] at fits
    scalar_tac
  have inside : (UScalar.cast .Usize j.file : Std.Usize).val < s.res.file_globals.val.length := by
    rw [eq,(lengths c).2.2]
    exact lt
  obtain ⟨v,read,val⟩ := Straight.result (alloc.vec.Vec.index_usize_spec s.res.file_globals _ inside)
  have same : v = j.globals := by
    rw [val]
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem inside,eq]
    exact at_
  change newContext (context j).common j.file j.obj = ok (context j)
  unfold newContext
  simp only [bald_input_types.FileId.index,bind_ok]
  change (do
    let row ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) s.res.file_globals
      (UScalar.cast .Usize j.file)
    ok (⟨(context j).common,j.file,j.obj,row,s.flags,false,(context j).has_ifuncs⟩ : FileCx (σ := σ))) = _
  rw [alloc.vec.Vec.index_slice_index,read,same]
  simp only [bind_tc_ok]
  rfl

/-- Observe the original binding through the translated scanner lookup. -/
theorem lookup (c : Columns p s) (i : Nat) (lt : i < p.files.length)
    (si : Std.Usize) (global : (jobs p s i).obj.first_global.val ≤ si.val) :
    let j := jobs p s i
    FileCx.global (context j) si =
      ok (p.binding.files[i]?.bind fun row => row[si.val - j.obj.first_global.val]?) := by
  let j := jobs p s i
  have row := (indexed c i lt).2.2.2.2.1
  dsimp only
  rw [row]
  unfold FileCx.global
  simp only [lift,bind_ok,Option.bind_some]
  have h := Usize.checked_sub_bv_spec si j.obj.first_global
  change j.obj.first_global.val ≤ si.val at global
  cases e : Usize.checked_sub si j.obj.first_global with
  | none => rw [e] at h; scalar_tac
  | some v =>
    rw [e] at h
    have eq : v.val = si.val - j.obj.first_global.val := by scalar_tac
    have read : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_input_types.GlobalId)
        j.globals v = ok j.globals.val[v.val]? := rfl
    simp only [j] at e read eq
    simp only [context,e,core.option.Try.branch,read,bind_ok,eq,core.option.Option.copied]

#print axioms fileId
#print axioms constructed
#print axioms lookup
end LinkReference.Equivalence.DriverScanPrograms
