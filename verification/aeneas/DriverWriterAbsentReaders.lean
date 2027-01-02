import DriverScanSeedsControls
import DriverPositiveExampleInput

/-! Reader control. Retain the backing files and the fields inspected
by the ordinary scan, including the actual PC32 against symbol 2 in
a.o. The other object has no relocations. This constructs projected
inputs, not a claim about parsing or symbol resolution. -/
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64
open bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports
namespace LinkReference.Equivalence.DriverWriterAbsent.Sample
open DriverScanSeeds DriverPositiveExample.PC Scan.Forms
open ScanHeardWitness (Toy some_ header)
open bald_reloc_records bald_layout_placement
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def raw (b : ByteArray) (small : b.size ≤ Std.Usize.max) : Slice Std.U8 :=
  .from (b.data.toList.map fun x => ⟨x.toBitVec⟩) (by simpa using small)

def aBytes := raw first (by rw [← one_is,one_size]; scalar_tac)
def bBytes := raw LinkShared.second (by
  rw [← LinkShared.Run.two_is,LinkShared.Run.two_size]; scalar_tac)

def pc : bald_elf_abi.Rela := ⟨3#u64,8589934594#u64,(-4)#i64⟩
def rel : Relocations := .Full (some_ [pc])
def empty : Relocations := .Full (.new _)
def text := {header 1#u32 6#u64 8#u64 with sh_offset := 64#u64}
def nilHead := header 0#u32 0#u64 0#u64
def dataHead := header 1#u32 3#u64 1#u64
def bss := header 8#u32 3#u64 0#u64

def caller := {ScanHeardWitness.object with
  data := aBytes
  e_machine := 62#u16
  first_global := 1#usize
  sections := some_ [nilHead,text,header 4#u32 64#u64 24#u64,dataHead,bss,nilHead,nilHead,nilHead]
  relas := ⟨some_ [0#u32,1#u32],some_ [rel],false,some_ []⟩}

def callee := {ScanHeardWitness.object with
  data := bBytes
  e_machine := 62#u16
  first_global := 1#usize
  sections := some_ [nilHead,header 1#u32 6#u64 1#u64,dataHead,bss,nilHead,nilHead]
  relas := ⟨.new _,.new _,false,.new _⟩}

theorem direct : Direct rel ∧ Direct empty := by
  constructor
  · intro i r h
    have mem : r ∈ [pc] := List.mem_of_getElem? (ScanHeardWitness.got h)
    obtain rfl := List.mem_singleton.mp mem
    left; decide +kernel
  · intro i r h
    have mem : r ∈ ([] : List bald_elf_abi.Rela) := List.mem_of_getElem? (ScanHeardWitness.got h)
    cases mem

-- Sample.readers overrides the placement methods in the default toy instance.
-- These reader lemmas hold for either choice.
set_option linter.concreteInstances false
variable [Calls Toy]

theorem bytes :
    ∃ b, bald_input_types.ObjectFile.section_bytes caller 1#usize = ok (.Ok b) ∧
      nats b = [72,141,5,0,0,0,0,195] := by
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_elf_abi.Shdr)
    caller.sections 1#usize = ok (some text) := rfl
  have off : (UScalar.cast .Usize 64#u64 : Std.Usize) = 64#usize := UScalar.eq_of_val_eq (by simp; rcases System.Platform.numBits_eq with h | h <;> simp [h])
  have sz : (UScalar.cast .Usize 8#u64 : Std.Usize) = 8#usize := UScalar.eq_of_val_eq (by simp; rcases System.Platform.numBits_eq with h | h <;> simp [h])
  obtain ⟨e,sum,wraps,is⟩ := Straight.plusSize 64#usize 8#usize (by scalar_tac)
  have en : e.val = 72 := by rw [is]; rfl
  obtain ⟨b,run,same⟩ := cut aBytes 64#usize e (by rw [en]; decide)
    (by rw [en]; change 72 ≤ 760; decide)
  refine ⟨b,?_,by rw [same,en]; kernel_rfl⟩
  have raw_ : caller.decompressed = none := rfl
  unfold bald_input_types.ObjectFile.section_bytes bald_input_types.stored
  simp only [raw_,get,bind_ok,text,header,lift,off,sz]
  simp only [*,show caller.data = aBytes from rfl]
  split
  · rename_i no; exact absurd no (by decide)
  · rename_i no; exact absurd no (by decide)
  · simp only [*,bind_ok,Bool.false_eq_true,ite_false]

theorem readPC : bald_input_types.ObjectFile.relas_for caller 1#usize = ok (.Ok rel) := by
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U32)
      caller.relas.slots 1#usize = ok (some 1#u32) := rfl
  have wide : (UScalar.cast .Usize 1#u32 : Std.Usize) = 1#usize := UScalar.eq_of_val_eq (by simp)
  obtain ⟨z,run,wraps,is⟩ := Straight.minusSize 1#usize 1#usize (Nat.le_refl _)
  have zero : z = 0#usize := UScalar.eq_of_val_eq (by rw [is]; rfl)
  have short : core.slice.Slice.is_empty caller.lazy_relas = ok true := rfl
  have at_ : bald_input_relocations.RelaTables.get caller.relas 1#usize = ok rel := by
    unfold bald_input_relocations.RelaTables.get
    rw [get]
    simp only [*,bind_ok,lift]
    rfl
  unfold bald_input_types.ObjectFile.relas_for bald_input_types.ObjectFile.lazy_relas_for
  simp only [short,ite_true,bind_ok,at_]

def Readable (j : Inputs Toy) (i : Std.Usize) : Prop :=
  ∃ rs b, bald_input_types.ObjectFile.relas_for j.obj i = ok (.Ok rs) ∧
    (∀ x : X86 (σ := Toy), X86.Insts.Bald_reloc_scan_loopRelocScanU8.section
      x (context j) i rs = ok (.Ok b)) ∧ Direct rs

theorem pcBytes (j : Inputs Toy) (same : j.obj = caller) : Readable j 1#usize := by
  obtain ⟨b,read,_⟩ := bytes
  refine ⟨rel,⟨b,true,(context j).common.notext_words⟩,by rw [same,readPC],?_,direct.1⟩
  intro x
  have full : Relocations.is_empty rel = ok false := by
    unfold Relocations.is_empty
    have len : Relocations.len rel = ok 1#usize := rfl
    simp only [len,bind_ok]; rfl
  have obj : (context j).obj = caller := same
  have head : Slice.index_usize caller.sections 1#usize = ok text := rfl
  have runs : bald_elf_types.SHF_EXECINSTR = ok 4#u64 := by
    simp only [bald_elf_types.SHF_EXECINSTR]; rw [Straight.shl _ _ (by decide)]; rfl
  have writes : bald_elf_types.SHF_WRITE = ok 1#u64 := by
    simp only [bald_elf_types.SHF_WRITE]; rw [Straight.shl _ _ (by decide)]; rfl
  unfold X86.Insts.Bald_reloc_scan_loopRelocScanU8.section
  simp only [full,obj,read,head,runs,writes,lift,bind_ok,Bool.false_eq_true,ite_false,
    core.result.Result.Insts.CoreOpsTry.branch]
  rfl

theorem other (j : Inputs Toy) (i : Std.Usize)
    (slot : j.obj.relas.slots.val[i.val]? = none) (lazy_ : j.obj.lazy_relas.val = []) :
    Readable j i := by
  refine ⟨empty,⟨.new _,false,false⟩,?_,?_,direct.2⟩
  · have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U32)
        j.obj.relas.slots i = ok none := congrArg ok slot
    have short : core.slice.Slice.is_empty j.obj.lazy_relas = ok true := by
      simp [core.slice.Slice.is_empty,lazy_]
    unfold bald_input_types.ObjectFile.relas_for bald_input_types.ObjectFile.lazy_relas_for
      bald_input_relocations.RelaTables.get
    simp only [short,ite_true,bind_ok,get,lift]
    rfl
  · intro x
    have nil : Relocations.is_empty empty = ok true := by
      unfold Relocations.is_empty
      have len : Relocations.len empty = ok 0#usize := rfl
      simp only [len,bind_ok]; rfl
    unfold X86.Insts.Bald_reloc_scan_loopRelocScanU8.section
    simp only [nil,bind_ok,ite_true,lift]
    rfl

#print axioms direct
#print axioms bytes
#print axioms readPC
#print axioms pcBytes
#print axioms other
end LinkReference.Equivalence.DriverWriterAbsent.Sample
