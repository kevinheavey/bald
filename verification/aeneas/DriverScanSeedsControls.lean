import DriverScanSeedsSections
import ScanHeardWitness

/-! Exercise the translated scan on two PC32 fields separated by NONE.
The witness supplies the section bytes and the external placement calls. -/
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64
open bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports
namespace LinkReference.Equivalence.DriverScanSeeds.Controls
open Scan.Static bald_reloc_scan_loop bald_reloc_records bald_layout_placement
open ScanHeardWitness (Toy some_ populated header)
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def pc (off : Std.U64) : bald_elf_abi.Rela := ⟨off,4294967298#u64,(-4)#i64⟩
def padding : bald_elf_abi.Rela := ⟨0#u64,0#u64,0#i64⟩
def table : Relocations := .Full (some_ [pc 4#u64,padding,pc 12#u64])

def object : bald_input_types.ObjectFile (σ := Toy) :=
  {populated.obj with relas := ⟨some_ [0#u32,1#u32],some_ [table],false,some_ []⟩}

def input : Inputs Toy where
  common := {populated.common with global_flags := some_ [6#u8,2#u8]}
  options := {ScanHeardWitness.options with files := some_ [object], relax := true, no_reloc_overflow := true}
  places := 0#u32
  obj := object
  file := 0#u32
  globals := populated.globals
  hasIfunc := fun _ => false
  emitSymtab := true
  pie := false

theorem static_input : Static input := by
  refine ⟨rfl,rfl,rfl,?_,?_,rfl,rfl⟩
  · change ∀ f ∈ [6#u8,2#u8], f &&& 1#u8 = 0#u8
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl | rfl) <;> rfl
  · simp [input]

theorem mixed : Direct table := by
  intro i r found
  have mem : r ∈ [pc 4#u64,padding,pc 12#u64] :=
    List.mem_of_getElem? (ScanHeardWitness.got found)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl <;> decide +kernel

private theorem relas : bald_input_types.ObjectFile.relas_for input.obj 1#usize = ok (.Ok table) := by
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U32)
      input.obj.relas.slots 1#usize = ok (some 1#u32) := rfl
  have wide : (UScalar.cast .Usize 1#u32 : Std.Usize) = 1#usize := UScalar.eq_of_val_eq (by simp)
  obtain ⟨z,run,wraps,is⟩ := Straight.minusSize 1#usize 1#usize (Nat.le_refl _)
  have zero : z = 0#usize := UScalar.eq_of_val_eq (by rw [is]; rfl)
  have empty : core.slice.Slice.is_empty input.obj.lazy_relas = ok true := rfl
  have at_ : bald_input_relocations.RelaTables.get input.obj.relas 1#usize = ok table := by
    unfold bald_input_relocations.RelaTables.get
    rw [get]
    simp only [*,bind_ok,lift]
    rfl
  unfold bald_input_types.ObjectFile.relas_for bald_input_types.ObjectFile.lazy_relas_for
  simp only [empty,ite_true,bind_ok,at_]

private theorem bytes (x : X86 (σ := Toy)) :
    X86.Insts.Bald_reloc_scan_loopRelocScanU8.section x (context input) 1#usize table =
      ok (.Ok ⟨ScanHeardWitness.code,true,false⟩) := by
  have full : Relocations.is_empty table = ok false := by
    unfold Relocations.is_empty
    have len : Relocations.len table = ok 3#usize := rfl
    simp only [len,bind_ok]; rfl
  have held : bald_input_types.ObjectFile.section_bytes (context input).obj 1#usize =
      ok (.Ok ScanHeardWitness.code) := ScanHeardWitness.section_code
  have head : Slice.index_usize (context input).obj.sections 1#usize =
      ok (header 1#u32 6#u64 16#u64) := rfl
  have runs : bald_elf_types.SHF_EXECINSTR = ok 4#u64 := by
    simp only [bald_elf_types.SHF_EXECINSTR]; rw [Straight.shl _ _ (by decide)]; rfl
  have writes : bald_elf_types.SHF_WRITE = ok 1#u64 := by
    simp only [bald_elf_types.SHF_WRITE]; rw [Straight.shl _ _ (by decide)]; rfl
  unfold X86.Insts.Bald_reloc_scan_loopRelocScanU8.section
  simp only [full,held,head,runs,writes,lift,bind_ok,Bool.false_eq_true,ite_false,
    core.result.Result.Insts.CoreOpsTry.branch]
  rfl

private theorem reads : Reads input 1#usize := by
  let place := 4294967295#u32
  refine ⟨place,rfl,fun _ _ => ⟨by decide,0#usize,6#u64,header 1#u32 6#u64 16#u64,
    ?_,rfl,rfl,fun _ => ⟨table,_,relas,bytes,mixed⟩⟩⟩
  have large : 2#u32 < place := by decide
  have found : PlacementTarget.output_section place = ok (some (~~~place)) := by
    unfold PlacementTarget.output_section
    simp only [PlacementTarget.MERGE,large,ite_true,lift,bind_ok,bald_layout_merge_types.OutputSectionId.from_u32]
  have yes : massert (core.option.Option.is_some (some (~~~place))) = ok () := Straight.holds _ rfl
  have cast : (UScalar.cast .Usize (~~~place) : Std.Usize) = 0#usize := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq,show (~~~place).val = 0 by decide,Nat.zero_mod]
    rfl
  unfold PlacementTarget.output_index
  simp only [*,lift,bind_ok]

theorem positive : ∃ x, start input = ok x ∧ x.options.keep_slots = true ∧
    scan_sections (target (σ := Toy)) x (context input) input.places ⟨1#usize,2#usize⟩ fresh =
      ok (.Ok (),x,fresh) := by
  obtain ⟨x,init,ready,run⟩ := scan_preserves input static_input 1#usize 2#usize
    ⟨0#usize,3#usize⟩ rfl (by decide) (by
      intro i lo hi
      have eq : i = 1#usize := UScalar.eq_of_val_eq (by
        change 1 ≤ i.val at lo
        change i.val < 2 at hi
        change i.val = 1
        omega)
      rw [eq]; exact reads)
  exact ⟨x,init,ready.keeps,run fresh⟩

def externalInput : Inputs Toy :=
  {input with common := {input.common with global_flags := some_ [1#u8,2#u8]}}

/-- Flip one binding decision. The selected PC32 class now has RC_SYMBOL,
and new_demands enables the translated import filter. -/
theorem interposed : ∃ x, start externalInput = ok x ∧ Scan.Classes.look x.classes 2 = 145 ∧
    seed x = ok {fresh with filter := some (Array.repeat 128#usize core.num.U64.MAX)} := by
  obtain ⟨t,selected,built⟩ := Scan.Classes.classes_exact false false true true true
  obtain ⟨u,made,lookup⟩ := Scan.Classes.static_class true true
  have same : t = u := by simpa using built.symm.trans made
  refine ⟨⟨externalInput.places,options externalInput,t⟩,?_,?_,?_⟩
  · change (do
      let table ← _root_.bald_reloc_scan_x86_64_classes.link_classes false
        (Array.make 5#usize [false,false,true,true,true])
      ok (⟨externalInput.places,options externalInput,table⟩ : X86 (σ := Toy))) = _
    simp only [selected,bind_tc_ok]
  · change Scan.Classes.look t 2 = _
    rw [same,lookup]
    decide
  · change demands.Demands.filter_imports fresh = _
    simp only [demands.Demands.filter_imports,bald_reloc_scan.import_filter.ImportFilter.enable,bind_ok]

theorem resolver : (context {input with hasIfunc := fun _ => true}).has_ifuncs = true := rfl

theorem weak : interposable (some_ [32#u8]) false false = false ∧
    interposable (some_ [32#u8]) false true = true := ⟨rfl,rfl⟩

theorem got_excluded : ¬ Direct (.Full (some_ [⟨4#u64,4294967305#u64,(-4)#i64⟩])) := by
  intro direct
  let r : bald_elf_abi.Rela := ⟨4#u64,4294967305#u64,(-4)#i64⟩
  obtain ⟨y,got,_⟩ := Scan.Static.read (.Full (some_ [r])) 0#usize (by decide +kernel)
  have same : some r = some y := by
    simpa [some_] using ScanHeardWitness.got (l := some_ [r] (by decide)) got
  have code := direct _ _ got
  rw [← Option.some.inj same] at code
  exact absurd code (by decide +kernel)

#print axioms positive
#print axioms interposed
#print axioms resolver
#print axioms weak
#print axioms got_excluded
end LinkReference.Equivalence.DriverScanSeeds.Controls
