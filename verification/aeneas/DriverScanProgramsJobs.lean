import DriverProductionSlots
import DriverProductionFlagsScan
import DriverProductionFeatures

/-! The first GNU fixed-address x86-64 scan. scan_pre enumerates files
and indexes placements at the same position. FileCx::new uses the file
number again to read resolution.file_globals. The parallel iterator and
the two constructors are outside these catalog roots. -/
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64
open bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports
namespace LinkReference.Equivalence.DriverScanPrograms
open DriverScanSeeds DriverProductionSlots bald_layout_placement

variable {σ : Type} [Foreign σ]

/-- The template supplies the common resolution, x86 options and other
scan-wide fields. Its object, row and placement are defaults only outside
the enumerated domain. The two tests are fixed by the GNU path. -/
structure Plan (σ : Type) [Foreign σ] where
  template : Inputs σ
  targets : Slice (ScanTargets (σ := σ))
  flags : Slice Std.U8
  decode : SharedTypes.Foreign.SymbolFeatures (model := σ) →
    bald_input_parse.bald_input_facts.symbol_features.SymbolFeatures

abbrev Plan.res (s : Plan σ) := s.template.common.resolution

/-- Resolution and Binding are two views of the same table. The row
extent is the allocation in bald-resolve-shards (first_global is clamped).
One empty row is still required for each file without globals. -/
structure Columns (p : BaldStage.Program σ) (s : Plan σ) : Prop where
  globals : s.res.globals.val = p.binding.globals
  numbers : s.res.file_globals.val.map (·.val) = p.binding.files
  allocated : List.Forall₂ (fun u row =>
    row.length = u.file.symbols.val.length - min u.file.first_global.val u.file.symbols.val.length)
    p.files p.binding.files
  placements : s.targets.val.length = p.files.length
  small : p.files.length ≤ 2^32

variable (p : BaldStage.Program σ) (s : Plan σ)

def objects : Slice (bald_input_types.ObjectFile (σ := σ)) :=
  if h : (p.files.map (·.file)).length ≤ Std.Usize.max then
    Slice.from (p.files.map (·.file)) h
  else Slice.new _

def jobs : Jobs σ := fun i =>
  let t := s.template
  let file : Std.U32 := ⟨BitVec.ofNat 32 i⟩
  { t with
    common := {t.common with
      global_flags := s.flags, lld := false, shared := false, preemptible := .Sparse ⟨[]⟩}
    options := {t.options with files := objects p}
    places := s.targets.val[i]?.getD t.places
    obj := (objects p).val[i]?.getD t.obj
    file := file
    globals := s.res.file_globals.val[file.val]?.getD t.globals
    hasIfunc := DriverProductionFeatures.hasIfunc ∘ s.decode
    pie := false }

variable {p s}

theorem lengths (c : Columns p s) :
    (objects p).val = p.files.map (·.file) ∧
    p.binding.files.length = p.files.length ∧
    s.res.file_globals.val.length = p.files.length := by
  have rows := c.allocated.length_eq.symm
  have fits : (p.files.map (·.file)).length ≤ Std.Usize.max := by
    rw [List.length_map,← c.placements]
    exact s.targets.property
  refine ⟨by simp only [objects,dite_eq_left fits,Slice.from_val],rows,?_⟩
  rw [← rows,← c.numbers,List.length_map]

/-- No defaults are read, even for duplicate occurrences. -/
theorem indexed (c : Columns p s) (i : Nat) (lt : i < p.files.length) :
    let j := jobs p s i
    j.file.val = i ∧ p.files[i]?.map (·.file) = some j.obj ∧
    s.targets.val[i]? = some j.places ∧
    s.res.file_globals.val[i]? = some j.globals ∧
    p.binding.files[i]? = some j.globals.val ∧
    j.globals.val.length = j.obj.symbols.val.length - j.obj.first_global.val := by
  obtain ⟨files,rows,n⟩ := lengths c
  have id : (jobs p s i).file.val = i := by
    change (BitVec.ofNat 32 i).toNat = i
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (lt.trans_le c.small)]
  have ids : s.res.file_globals.val[i]? = some (jobs p s i).globals := by
    change _ = some (s.res.file_globals.val[(jobs p s i).file.val]?.getD _)
    rw [id,List.getElem?_eq_getElem (show i < s.res.file_globals.val.length by omega)]
    rfl
  have row : p.binding.files[i]? = some (jobs p s i).globals.val := by
    rw [← c.numbers,List.getElem?_map,ids]
    rfl
  have obj : p.files[i]?.map (·.file) = some (jobs p s i).obj := by
    change _ = some ((objects p).val[i]?.getD _)
    rw [files,List.getElem?_map,List.getElem?_eq_getElem lt]
    rfl
  refine ⟨id,obj,?_,ids,row,?_⟩
  · change _ = some (s.targets.val[i]?.getD _)
    rw [List.getElem?_eq_getElem (show i < s.targets.val.length by rw [c.placements]; exact lt)]
    rfl
  · have h := (List.forall₂_iff_get.mp c.allocated).2 i lt (by omega)
    rw [List.getElem?_eq_getElem lt] at obj
    rw [List.getElem?_eq_getElem (show i < p.binding.files.length by omega)] at row
    simp only [List.get_eq_getElem,Option.map_some,Option.some.injEq] at obj row h
    rw [obj,row] at h
    omega

#print axioms lengths
#print axioms indexed
end LinkReference.Equivalence.DriverScanPrograms
