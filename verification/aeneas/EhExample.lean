import EhFacts
import ScanHeardWitness
import Evaluate
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64 bald_reloc_scan_x86_64.bald_reloc_scan
/-! The `.eh_frame` of an object in a position-independent image in GNU mode, with one record for the function `f` of the object. Its address has 64 bits, and the writer
turns it into a distance, so the scan asks for nothing. -/
namespace EhExample
open Scan.Static Scan.Loop bald_reloc_scan_loop bald_reloc_records bald_layout_placement
open ScanHeardWitness (header)
open bald_eh_frame_policy (ConvertedFields)
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

inductive Frames | mk

local instance : Foreign Frames := { SharedTypes.units Frames with
  type0 := Unit
  type1 := Unit
  type2 := Unit
  type3 := Unit
  type4 := Unit
  type5 := Unit
  type6 := Std.U32 }

def few {T : Type} (l : List T) (h : l.length ≤ 64 := by first | decide | simp) : Slice T := Slice.from l (by scalar_tac)

/-- A CIE without augmentation, and an FDE behind it. The address of `f` is at 32. -/
def frame : Slice Std.U8 := few [0x14#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,1#u8,0#u8,1#u8,0x78#u8,0x10#u8,0xc#u8,7#u8,8#u8,0x90#u8,1#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,
  0x14#u8,0#u8,0#u8,0#u8,0x1c#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,1#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8]
/-- What `bald_eh_frame_rewrite::fields` returns for it. -/
def changed : alloc.vec.Vec Std.U64 := .from [32#u64] (by simp; scalar_tac)

/-- The code goes into the output, and place 1 is for `.eh_frame`. No section is dropped. -/
local instance : Calls Frames := by
  constructor
  foreign_fn bald_eh_frame_rewrite.fields => fun _ _ _ => ok (.Ok changed)
  foreign_fn bald_layout_placement.ScanTargets.indices => fun _ => ok ⟨0#usize,3#usize⟩
  foreign_fn bald_layout_placement.ScanTargets.get => fun _ i => ok (some (if i = 2#usize then 1#u32 else 4294967295#u32))
  all_goals intros; exact fail .panic

def rela : bald_elf_abi.Rela := ⟨32#u64,4294967297#u64,0#i64⟩

def object : bald_input_types.ObjectFile (σ := Frames) := by
  constructor
  case symbols => exact few [⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩,⟨1#u32,2#u8,0#u8,1#u16,0#u64,1#u64⟩]
  case first_global => exact 2#usize
  case sections => exact few [header 0#u32 0#u64 0#u64,header 1#u32 6#u64 1#u64,header 1#u32 2#u64 48#u64]
  case data => exact frame
  case relas => exact ⟨few [0#u32,0#u32,1#u32],few [.Full (few [rela])],false,Slice.new _⟩
  case e_machine => exact 62#u16
  all_goals nothing

def names : bald_resolve_types.Resolution (σ := Frames) := by
  constructor
  case shards => exact ⟨alloc.vec.Vec.new _,none⟩
  case file_globals => exact .from [few []] (by simp; scalar_tac)
  all_goals nothing

def common : bald_reloc_scan.ScanCommonInputs (σ := Frames) := by
  constructor
  case resolution => exact names
  case preemptible => exact .Dense (Slice.new _)
  case section_flags => exact few [6#u64]
  case pic => exact true
  all_goals nothing

def cx : FileCx (σ := Frames) := by
  constructor
  case common => exact common
  case obj => exact object
  all_goals nothing

def rows : Relocations := .Full (few [rela])

open Evaluate in
run_def section_ : bald_input_types.ObjectFile.sym_real_section object 1#usize
open Evaluate in
run_def bytes_ : bald_input_types.ObjectFile.section_bytes object 2#usize
open Evaluate in
run_def relas_ : bald_input_types.ObjectFile.relas_for object 2#usize
open Evaluate in
run_def dropped_ : bald_reloc_scan_eh_x86_64.all_dropped cx 2#usize rows 0#u32
open Evaluate in
run_def globals_ : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Slice bald_input_types.GlobalId)) cx.common.resolution.file_globals (UScalar.cast .Usize cx.file)

theorem defined : bald_input_types.ObjectFile.sym_real_section object 1#usize = ok (some 1#u32) := section__run
theorem bytes_are : bald_input_types.ObjectFile.section_bytes object 2#usize = ok (.Ok frame) := bytes__run
theorem relas_are : bald_input_types.ObjectFile.relas_for object 2#usize = ok (.Ok rows) := relas__run
theorem none_dropped : bald_reloc_scan_eh_x86_64.all_dropped cx 2#usize rows 0#u32 = ok false := dropped__run

def Good (s : ConvertedFields) : Prop := s.section = 2#usize ∧ (s.fields = none ∨ s.fields = some changed)

theorem facts : Facts cx 2#usize rows 0#u32 (alloc.vec.Vec.new _) false (fun r => decide (r.r_offset ∈ changed.val)) Good where
  live no := by cases no
  sorted := .nil
  forward _ m := by cases m
  records _ := none_dropped
  start := ⟨_,rfl,rfl,.inl rfl⟩
  own := by
    refine ⟨few [],globals__run,fun s good i r get one => ?_⟩
    have at_ : [rela][i.val]? = some r := ScanHeardWitness.got get
    obtain ⟨zero,rfl⟩ : i.val = 0 ∧ r = rela := by
      rcases e : i.val with _ | n <;> rw [e] at at_ <;> simp at at_
      exact ⟨rfl,at_.symm⟩
    refine contains_exact cx rfl rfl 2#usize frame bytes_are changed rfl (by simp [changed]) (few []) s good rela one true ?_
    unfold Defined
    rw [ite_eq_left (by decide +kernel)]
    exact ⟨some 1#u32,fun n e => by
      obtain rfl : n = 1#usize := UScalar.eq_of_val_eq (e.trans (by decide +kernel))
      exact defined,rfl⟩

def start : demands.Demands := by constructor <;> nothing

theorem no_global (si : Std.Usize) (g) : FileCx.global cx si ≠ ok (some g) := by
  intro is
  rw [global_exact] at is
  unfold globalAt at is
  split at is
  · rw [show cx.globals.val = [] from rfl] at is
    simp at is
  · simp at is

/-- **The scan of this section returns, and notes nothing**: the writer computes the distance to `f` itself. -/
theorem frame_quiet : ∃ b, bald_reloc_scan_eh_x86_64.scan cx 2#usize start 0#u32 = ok (.Ok (),b) ∧ b.got.val = [] ∧ b.absolute.val = [] ∧ ∀ y, y ∉ b.imports.val := by
  obtain ⟨b,run,grows⟩ := frame_notes facts ⟨fun g m => (by cases m),fun g m => (by cases m)⟩ rfl (by decide)
    (fun si low high => absurd (show si.val < 2 from high) (Nat.not_lt.mpr low)) ⟨by decide,by decide⟩ relas_are (fun _ => []) (fun _ => []) (fun _ => false)
    (fun i r get => by
      have at_ : [rela][i.val]? = some r := ScanHeardWitness.got get
      obtain rfl : r = rela := by
        rcases e : i.val with _ | n <;> rw [e] at at_ <;> simp at at_
        exact at_.symm
      exact .own (fun si g _ is => (no_global si g is).elim) (by decide +kernel) (by decide +kernel) (fun no => absurd no (by decide +kernel)) fun _ _ => ⟨rfl,by decide +kernel,by decide +kernel⟩)
    start 0 (fun _ h => by cases h) (by
      change Room start 1
      constructor <;> (simp only [start,noted,called,stubs]; simp; scalar_tac))
  exact ⟨b,run,by rw [grows.got]; rfl,by rw [grows.words]; rfl,fun y m => by rcases (grows.uses y).mp m with m | m <;> cases m⟩

#print axioms facts
#print axioms frame_quiet
end EhExample
