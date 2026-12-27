import DriverScanTargetsDispatch
import DriverScanSeedsControls

/-! A full range over the existing mixed PC32/NONE input, with a
dropped null row, target output zero for section one and a merge.
Change the output or tag without changing the object. -/
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64
open bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports
namespace LinkReference.Equivalence.DriverScanTargetsControls
open DriverScanTargets DriverScanSeeds DriverScanSeeds.Controls DriverProductionSlots
open ScanHeardWitness (Toy some_)
open bald_layout_placement bald_reloc_records
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def rows (tag : Std.U32) : Rows :=
  some_ [⟨0#u32,0#u64⟩,⟨tag,7#u64⟩,⟨2#u32,3#u64⟩] (by simp)

def first := 4294967295#u32

def output : Output :=
  ⟨.new _,6#u64,1#u32,none,1#u64,32#u64,0#u64,0#u64,0#u64,0#u64,
   0#u16,0#u16,0#u8,false,0#u8,0#u8⟩

def program : BaldStage.Program Toy :=
  ⟨⟨[],[],[],false,false,{},[]⟩,
    [⟨input.obj,fun j => if j = 1 then [pc 4#u64,padding,pc 12#u64] else []⟩],
    ⟨input.common.resolution.globals.val,[input.globals.val],fun _ _ => false⟩,fun _ _ => true⟩

def stage (tag : Std.U32) : BaldStage.Sections :=
  ⟨[output],fun _ j => (rows tag).val[j]?,[],fun _ => [],[],[],none,[]⟩

def view (t : ScanTargets (σ := Toy)) : Rows :=
  rows (if (show Std.U32 from t) = 0#u32 then first else t)

abbrev base : Calls Toy := inferInstance
local instance : Calls Toy := install base view

def access : Access Toy := installed base view

theorem tables : Tables access program (stage first) input :=
  ⟨rfl,by intro u found; cases Option.some.inj found; rfl,fun _ => rfl,rfl⟩

theorem placed : Placed (stage first) input.file.val := by
  intro j row atRow
  have mem : row ∈ (rows first).val := List.mem_of_getElem? atRow
  simp only [rows,some_,Slice.from_val,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact .drop rfl
  · exact .whole 0#u32 (by decide) (by decide) (by decide)
  · exact .merge rfl

private theorem code : Reader input 1#usize := by
  refine ⟨table,⟨ScanHeardWitness.code,true,false⟩,?_,?_,mixed⟩
  · have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U32)
        input.obj.relas.slots 1#usize = ok (some 1#u32) := rfl
    have wide : (UScalar.cast .Usize 1#u32 : Std.Usize) = 1#usize := UScalar.eq_of_val_eq (by simp)
    obtain ⟨z,run,wraps,is⟩ := Straight.minusSize 1#usize 1#usize (Nat.le_refl _)
    have zero : z = 0#usize := UScalar.eq_of_val_eq (by rw [is]; rfl)
    have empty : core.slice.Slice.is_empty input.obj.lazy_relas = ok true := rfl
    have got : bald_input_relocations.RelaTables.get input.obj.relas 1#usize = ok table := by
      unfold bald_input_relocations.RelaTables.get
      rw [get]
      simp only [*,bind_ok,lift]
      rfl
    unfold bald_input_types.ObjectFile.relas_for bald_input_types.ObjectFile.lazy_relas_for
    simp only [empty,ite_true,bind_ok,got]
  · intro x
    have full : Relocations.is_empty table = ok false := by
      unfold Relocations.is_empty
      have len : Relocations.len table = ok 3#usize := rfl
      rw [len,bind_ok]; rfl
    have held : bald_input_types.ObjectFile.section_bytes (context input).obj 1#usize =
        ok (.Ok ScanHeardWitness.code) := ScanHeardWitness.section_code
    have head : Slice.index_usize (context input).obj.sections 1#usize =
        ok (ScanHeardWitness.header 1#u32 6#u64 16#u64) := rfl
    have runs : bald_elf_types.SHF_EXECINSTR = ok 4#u64 := by
      rw [bald_elf_types.SHF_EXECINSTR,Straight.shl _ _ (by decide)]; rfl
    have writes : bald_elf_types.SHF_WRITE = ok 1#u64 := by
      rw [bald_elf_types.SHF_WRITE,Straight.shl _ _ (by decide)]; rfl
    unfold X86.Insts.Bald_reloc_scan_loopRelocScanU8.section
    simp only [full,held,head,runs,writes,lift,bind_ok,Bool.false_eq_true,ite_false,
      core.result.Result.Insts.CoreOpsTry.branch]
    rfl

theorem loaded : Loaded program (stage first) input := by
  intro j u row id out head _ here whole _ _ _ _
  have lt : j.val < 3 := (List.getElem?_eq_some_iff.mp here).1
  have cases_ : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
  rcases cases_ with h | h | h
  · rw [h] at here
    have same : row = ⟨0#u32,0#u64⟩ := Option.some.inj here.symm
    rw [same] at whole
    exact absurd (DriverScanTargetsDispatch.above whole) (by decide)
  · rw [show j = 1#usize from UScalar.eq_of_val_eq h]
    exact code
  · rw [h] at here
    have same : row = ⟨2#u32,3#u64⟩ := Option.some.inj here.symm
    rw [same] at whole
    exact absurd (DriverScanTargetsDispatch.above whole) (by decide)

theorem full_range : DirectFile input ∧ scanFile input = some quiet :=
  ⟨sections tables static_input placed loaded,quiet_file tables static_input placed loaded⟩

theorem past : ScanTargets.get input.places 3#usize = ok none :=
  (outside access _ _).mpr (by decide +kernel)

theorem reserved : ¬ Reads {input with places := 1#u32} 1#usize := by
  rintro ⟨t,hit,more⟩
  rw [get access] at hit
  have same : t = 1#u32 := by
    have h : ok (some 1#u32) = ok (some t) := hit
    simpa using h.symm
  subst t
  exact (more (by decide) (by decide)).1 rfl

/-- Changing the encoded output from 0 to 1 must fail for this
one-element flag vector. -/
theorem too_far : ¬ Reads {input with places := 4294967294#u32} 1#usize := by
  rintro ⟨t,hit,more⟩
  rw [get access] at hit
  have same : t = 4294967294#u32 := by
    have h : ok (some 4294967294#u32) = ok (some t) := hit
    simpa using h.symm
  subst t
  obtain ⟨_,k,flags,_,run,found,_⟩ := more (by decide) (by decide)
  have stored : DriverScanTargets.Stored {stage first with outputs := [output,output]} 4294967294#u32 :=
    .whole 1#u32 (by decide) (by decide) (by decide)
  obtain ⟨_,_,made,_,eq,_⟩ := decode stored (by decide) (by decide)
  have value : k.val = 1 := by
    have h := made.symm.trans run
    simp only [ok.injEq] at h
    rw [← h,eq]; rfl
  rw [value] at found
  change none = some flags at found
  contradiction

open DriverScanTargetsDispatch

/-- Clearing only SHF_ALLOC on output zero suppresses the reader for
input one. The PC32 rows and executable input flags stay unchanged. -/
theorem load_switch : Picks program (stage first) 0 1 ∧
    ¬ Picks program {stage first with outputs := [{output with flags := 4#u64}]} 0 1 := by
  constructor
  · obtain ⟨r,run,eq⟩ := bald_output_apply_types.output_exact first
    have which : r = some 0#u32 := (eq _).mpr (by decide)
    refine ⟨⟨input.obj,fun j => if j = 1 then [pc 4#u64,padding,pc 12#u64] else []⟩,
      ⟨first,7#u64⟩,0#u32,output,ScanHeardWitness.header 1#u32 6#u64 16#u64,
      rfl,rfl,run.trans (congrArg ok which),rfl,rfl,by decide⟩
  · rintro ⟨_,_,_,out,_,_,_,_,atOutput,_,both⟩
    have mem : out ∈ [{output with flags := 4#u64}] := List.mem_of_getElem? atOutput
    cases List.mem_singleton.mp mem
    exact (allocated both).1 rfl

#print axioms full_range
#print axioms load_switch
#print axioms past
#print axioms reserved
#print axioms too_far
end LinkReference.Equivalence.DriverScanTargetsControls
