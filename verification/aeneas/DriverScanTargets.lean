import DriverScanTargetsRows
import DriverProductionSlots

/-! One complete range of a regular x86-64 file. Recover each input
header at the original number and the flags at the decoded output
number. Only the loaded intersection needs a relocation reader. -/
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64
open bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports
namespace LinkReference.Equivalence.DriverScanTargets
open DriverScanSeeds DriverProductionSlots bald_layout_placement

variable {σ : Type} [Foreign σ] [Calls σ]
  {a : Access σ} {program : BaldStage.Program σ} {s : BaldStage.Sections} {p : Inputs σ}

/-- Whole-table correspondence at the call of scan_pre. The placement
borrow may differ in every offset. Flags are collected in output order,
as in bald-layout-dyn-inputs/src/inputs.rs. -/
structure Tables (a : Access σ) (program : BaldStage.Program σ)
    (s : BaldStage.Sections) (p : Inputs σ) : Prop where
  files : p.options.files.val = program.files.map (·.file)
  size : ∀ u, program.files[p.file.val]? = some u →
    (a.view p.places).val.length = u.file.sections.val.length
  targets : ∀ j, (a.view p.places).val[j]?.map (·.out_sec) =
    (s.placements p.file.val j).map (·.out_sec)
  flags : p.common.section_flags.val = s.outputs.map (·.flags)

def Placed (s : BaldStage.Sections) (f : Nat) : Prop :=
  ∀ j row, s.placements f j = some row → Stored s row.out_sec

theorem header (tables : Tables a program s p) (static : DriverScanSeeds.Static p) :
    ∃ u, program.files[p.file.val]? = some u ∧ u.file = p.obj ∧
      ScanTargets.indices p.places = ok ⟨0#usize,u.file.sections.len⟩ := by
  have obj := static.object
  rw [tables.files,List.getElem?_map] at obj
  obtain ⟨u,found,same⟩ := Option.map_eq_some_iff.mp obj
  have len : (a.view p.places).len = u.file.sections.len :=
    UScalar.eq_of_val_eq (tables.size u found)
  exact ⟨u,found,same,by rw [(indices a p.places).1,len]⟩

/-- Exact section identity on both sides. Dropped and merged targets
return before the output lookup. -/
theorem guard_row (tables : Tables a program s p) (static : DriverScanSeeds.Static p)
    (placed : Placed s p.file.val) (j : Std.Usize) (lt : j.val < p.obj.sections.val.length) :
    ∃ u row head, program.files[p.file.val]? = some u ∧
      s.placements p.file.val j.val = some row ∧
      ScanTargets.get p.places j = ok (some row.out_sec) ∧ row.out_sec ≠ 1#u32 ∧
      u.file.sections.val[j.val]? = some head ∧ p.obj.sections.val[j.val]? = some head ∧
      (row.out_sec ≠ 0#u32 → row.out_sec ≠ 2#u32 →
        ∃ index out, PlacementTarget.output_index row.out_sec = ok index ∧
          bald_output_apply_types.bald_layout_placement.PlacementTarget.output_section row.out_sec = ok (some (~~~row.out_sec)) ∧
          index.val = (~~~row.out_sec).val ∧ s.outputs[index.val]? = some out ∧
          (context p).common.section_flags.val[index.val]? = some out.flags) := by
  obtain ⟨u,file,same,_⟩ := header tables static
  have inside : j.val < (a.view p.places).val.length := by rw [tables.size u file,same]; exact lt
  have hit := tables.targets j.val
  rw [List.getElem?_eq_getElem inside,Option.map_some] at hit
  obtain ⟨row,atRow,_⟩ := Option.map_eq_some_iff.mp hit.symm
  have stored := placed _ _ atRow
  refine ⟨u,row,_,file,atRow,?_,no_frame stored,?_,List.getElem?_eq_getElem lt,?_⟩
  · rw [get a,tables.targets,atRow]; rfl
  · rw [same]; exact List.getElem?_eq_getElem lt
  · intro drop merge
    obtain ⟨k,out,run,which,value,found⟩ := decode stored drop merge
    refine ⟨k,out,run,which,value,found,?_⟩
    change p.common.section_flags.val[k.val]? = _
    rw [tables.flags,List.getElem?_map,found]; rfl

def Reader (p : Inputs σ) (j : Std.Usize) : Prop :=
  ∃ rows text, bald_input_types.ObjectFile.relas_for p.obj j = ok (.Ok rows) ∧
    (∀ x : X86 (σ := σ), X86.Insts.Bald_reloc_scan_loopRelocScanU8.section
      x (context p) j rows = ok (.Ok text)) ∧ Direct rows

/-- The remaining reader obligation uses only stage lookups. No scan
target reads, converted indices or common flags appear in it. -/
def Loaded (program : BaldStage.Program σ) (s : BaldStage.Sections) (p : Inputs σ) : Prop :=
  ∀ (j : Std.Usize) u row id out head,
    program.files[p.file.val]? = some u → s.placements p.file.val j.val = some row →
    bald_output_apply_types.bald_layout_placement.PlacementTarget.output_section row.out_sec = ok (some id) → s.outputs[id.val]? = some out →
    u.file.sections.val[j.val]? = some head →
    out.flags &&& 2#u64 ≠ 0#u64 → head.sh_flags &&& 2#u64 ≠ 0#u64 → Reader p j

theorem allocated {x y : Std.U64} (both : x &&& y &&& 2#u64 ≠ 0#u64) :
    x &&& 2#u64 ≠ 0#u64 ∧ y &&& 2#u64 ≠ 0#u64 := by
  have assoc (a b : Std.U64) : a &&& b &&& 2#u64 = a &&& (b &&& 2#u64) :=
    UScalar.eq_of_val_eq (by simp only [UScalar.val_and,Nat.and_assoc])
  have comm : x &&& y = y &&& x := UScalar.eq_of_val_eq (by simp only [UScalar.val_and,Nat.and_comm])
  constructor
  · intro zero
    apply both
    rw [comm,assoc,zero]
    exact UScalar.eq_of_val_eq (by rw [UScalar.val_and]; exact Nat.and_zero _)
  · intro zero
    apply both
    rw [assoc,zero]
    exact UScalar.eq_of_val_eq (by rw [UScalar.val_and]; exact Nat.and_zero _)

theorem reads (tables : Tables a program s p) (static : DriverScanSeeds.Static p)
    (placed : Placed s p.file.val) (loaded : Loaded program s p)
    (j : Std.Usize) (lt : j.val < p.obj.sections.val.length) : Reads p j := by
  obtain ⟨u,row,head,file,atRow,hit,ordinary,source,own,more⟩ := guard_row tables static placed j lt
  refine ⟨_,hit,fun drop merge => ⟨ordinary,?_⟩⟩
  obtain ⟨index,out,run,which,value,found,flags⟩ := more drop merge
  refine ⟨index,out.flags,head,run,flags,own,fun both => ?_⟩
  rw [value] at found
  exact loaded j u row _ out head file atRow which found source (allocated both).1 (allocated both).2

theorem sections (tables : Tables a program s p) (static : DriverScanSeeds.Static p)
    (placed : Placed s p.file.val) (loaded : Loaded program s p) : DirectFile p := by
  obtain ⟨u,_,same,run⟩ := header tables static
  rw [same] at run
  exact ⟨static,_,_,run,Nat.zero_le _,fun j _ lt => reads tables static placed loaded j lt⟩

theorem quiet_file (tables : Tables a program s p) (static : DriverScanSeeds.Static p)
    (placed : Placed s p.file.val) (loaded : Loaded program s p) : scanFile p = some quiet :=
  scanned (sections tables static placed loaded)

#print axioms header
#print axioms guard_row
#print axioms allocated
#print axioms reads
#print axioms sections
#print axioms quiet_file
end LinkReference.Equivalence.DriverScanTargets
