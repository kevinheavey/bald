import MergeStageInputs
import FinishWitness
import SharedObjects
import MergeSmallExamples

/-! The object of MergeStageExample as a file that both linkers read. Its section of constants is the only merge input. -/
namespace bald_layout_bin_merge_finish.Files
open Aeneas Aeneas.Std Result
open BaldStage LinkObjects LinkReference
open LinkPlan hiding place
open Relr.Elf.Objects (readInfoAs)
open _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_core (MergeInputId)
open Constants (matching)
open MergeStageExample (demand)
open SharedObjects (settings)
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

def headers : List bald_output_apply_types.bald_elf_abi.Shdr :=
  [⟨0#u32,0#u32,0#u64,0#u64,0#u64,0#u64,0#u32,0#u32,0#u64,0#u64⟩,
   ⟨14#u32,3#u32,0#u64,0#u64,120#u64,43#u64,0#u32,0#u32,1#u64,0#u64⟩,
   ⟨1#u32,1#u32,6#u64,0#u64,64#u64,1#u64,0#u32,0#u32,4#u64,0#u64⟩,
   ⟨30#u32,1#u32,18#u64,0#u64,65#u64,2#u64,0#u32,0#u32,1#u64,1#u64⟩,
   ⟨22#u32,2#u32,0#u64,0#u64,72#u64,48#u64,1#u32,1#u32,8#u64,24#u64⟩]
def constants : bald_output_apply_types.bald_elf_abi.Shdr := ⟨30#u32,1#u32,18#u64,0#u64,65#u64,2#u64,0#u32,0#u32,1#u64,1#u64⟩
def names : List Std.U8 := [0#u8,46#u8,116#u8,101#u8,120#u8,116#u8,0#u8,95#u8,115#u8,116#u8,97#u8,114#u8,116#u8,0#u8,46#u8,115#u8,116#u8,114#u8,116#u8,97#u8,98#u8,0#u8,46#u8,115#u8,121#u8,109#u8,116#u8,97#u8,98#u8,0#u8,
  46#u8,114#u8,111#u8,100#u8,97#u8,116#u8,97#u8,46#u8,99#u8,115#u8,116#u8,49#u8,0#u8]
theorem size : MergeStageExample.object.size = 488 := by decide +kernel

/-- The object, as Bald reads it. -/
def object : Parsed Unit :=
  let u := SharedObjects.object MergeStageExample.object (by rw [size]; decide) headers names [SharedObjects.null,⟨7#u32,16#u8,0#u8,2#u16,0#u64,0#u64⟩]
  { u with file.gsym_meta := FinishSample.slice [⟨6#u32,0#u32,6#u64,2829526883#u64⟩] }

theorem bytes_same : bytesOf object.file.data = MergeStageExample.object := by
  simp only [object,SharedObjects.bytes_same]

/-- **Both linkers read the same in it.** -/
theorem reading : SameReading [object] [MergeStageExample.object] := by
  refine .cons (fun f read => ?_) .nil
  have h : (readInfoAs 8 1 MergeStageExample.object).toOption.map (ReadsCheck.agree object MergeStageExample.object) = some true := by decide +kernel
  rw [read] at h
  exact ReadsCheck.reads read bytes_same (Option.some.inj h)

def look : Lookup := ⟨fun n => n.foldl (fun h c => (h*31+c) % 2^64) 0,fun n => n.length % 16⟩

/-- Bald indexes the file's one global, `_start`, in shard six. -/
theorem start_indexed : ∃ f, (readInfoAs 8 1 MergeStageExample.object).toOption = some f ∧ Indexed look object MergeStageExample.object f := by
  have h : (readInfoAs 8 1 MergeStageExample.object).toOption.map (ReadsCheck.tabled look object MergeStageExample.object) = some true := by decide +kernel
  obtain ⟨f,read,tables⟩ := Option.map_eq_some_iff.mp h
  exact ⟨f,read,ReadsCheck.indexed (fun _ => Nat.mod_lt _ (by decide)) tables⟩

theorem same_files {i} (files : (LinkResolve.select i).map LinkResolve.Object.fileSlot = [none,some 0]) : SameFiles settings demand [MergeStageExample.object] matching i where
  length := rfl
  distinct := by decide
  same all contents k b n at_ slot := by
    obtain ⟨_,members,rfl⟩ := contents
    cases members
    have low : k < 1 := (List.getElem?_eq_some_iff.mp at_).1
    obtain rfl : k = 0 := by omega
    cases slot
    cases at_
    refine ⟨_,rfl,?_,fun f g rf rg => by cases rf.symm.trans rg; exact Edited.Moved.refl rf⟩
    have h := MergeStageExample.stays
    split at h
    · rename_i t ran; exact .edited (new := none) ran
    · cases h
  small _ _ h := h
  selected n := by rw [files]; simp [matching]
  ordered := by decide
  note := rfl
  identity _ _ _ no := nomatch no

/-- The program has some of the parts of this file. -/
theorem kept {j} {x : LinkResolve.Input × List Part × List Absolute} (ran : selectParts false demand.request.options .reference x.1 x.2.1 x.2.2 = .ok j) : ∀ p ∈ (Named.unframed j).parts, p ∈ x.2.1 := fun p mp => by
  obtain ⟨start,_,_,_,_,parts⟩ := selected ran
  have mp := (List.mem_filter.mp mp).1
  rw [parts] at mp
  unfold alive keptBy at mp
  exact (List.mem_filter.mp (List.mem_filter.mp mp).1).1

theorem seen {j x} (read : decodeWith [MergeStageExample.object] [] demand.request.options .reference = .ok x) (ran : selectParts false demand.request.options .reference x.1 x.2.1 x.2.2 = .ok j)
    (files : (LinkResolve.select x.1).map LinkResolve.Object.fileSlot = [none,some 0]) {placed} : Sees settings demand [MergeStageExample.object] matching ⟨Named.unframed j,none,placed⟩ where
  world := by
    refine ⟨_,x.1,x.2.1,⟨[],x.2.2,rfl,read⟩,same_files files,fun p mp => ?_⟩
    have mp : p ∈ (Named.unframed j).parts ++ [] := mp
    rw [List.append_nil] at mp
    exact ⟨kept ran p mp,by simpa using (List.mem_filter.mp mp).2⟩

theorem info : (readInfoAs 8 1 MergeStageExample.object).toOption.map (fun f => (f.sections[3]?).any fun s => s.index == 3 && Edited.lasting s && s.kind == 1 &&
    !Edited.unwinds MergeStageExample.object f s && f.sections.toList.all fun r => !r.relocations) = some true := by decide +kernel

/-- The section, as Bald reads its bytes. -/
theorem bytes_read : ∃ got, bald_output_apply_types.bald_input_types.stored object.file.data constants = ok got ∧ got.val = [42#u8,42#u8] := by
  obtain ⟨stop,run,wraps,is⟩ := Straight.plusSize 65#usize 2#usize (by scalar_tac)
  obtain rfl : stop = 67#usize := UScalar.eq_of_val_eq is
  have data : object.file.data.val = SharedObjects.raw MergeStageExample.object := Slice.from_val _ _
  unfold bald_output_apply_types.bald_input_types.stored
  split
  · rename_i no; cases no
  · rename_i no; cases no
  simp only [constants,lift,bind_ok,Bool.false_eq_true,ite_false,_root_.bald_layout_bin_merge_dedup.Small.small64 65#u64 65#usize rfl (by decide),
    _root_.bald_layout_bin_merge_dedup.Small.small64 2#u64 2#usize rfl (by decide),run,wraps,core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index]
  split
  · refine ⟨_,rfl,?_⟩
    have cut : (SharedObjects.raw MergeStageExample.object).slice 65 67 = [42#u8,42#u8] := by decide +kernel
    simpa [data] using cut
  · rename_i no
    refine absurd ⟨by decide,?_⟩ no
    have : object.file.data.val.length = 488 := by rw [data,SharedObjects.raw_length,size]
    show 67 ≤ object.file.data.val.length
    rw [this]; decide

theorem is_section : ∃ f s got, IsSection [MergeStageExample.object] 0 3 f s ∧ Merges object 3 constants got f s ∧ got.val = [42#u8,42#u8] := by
  have h := info
  cases read : readInfoAs 8 1 MergeStageExample.object with
  | error => rw [read] at h; cases h
  | ok f =>
    rw [read] at h
    have h := Option.some.inj h
    dsimp only at h
    cases at_ : f.sections[3]? with
    | none => rw [at_] at h; cases h
    | some s =>
    rw [at_,Option.any_some] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,List.all_eq_true] at h
    obtain ⟨⟨⟨⟨index,last⟩,kind⟩,named⟩,none_⟩ := h
    obtain ⟨got,ran,is⟩ := bytes_read
    have here : s ∈ f.sections.toList := by
      obtain ⟨lt,eq⟩ := Array.getElem?_eq_some_iff.mp at_
      rw [← eq]; exact Array.getElem_mem_toList lt
    refine ⟨f,s,got,⟨⟨_,rfl,read⟩,here,index,by decide,last⟩,⟨rfl,?_,ran,?_,⟨0,rfl⟩,by decide,by rw [bytes_same]; exact named,fun r mr rel => by rw [none_ r mr] at rel; cases rel⟩,is⟩
    · have : object.file.data.val.length = 488 := by have := congrArg ByteArray.size bytes_same; rw [size] at this; simpa [bytesOf,ByteArray.size] using this
      rw [this]; decide
    · rw [is]; exact ⟨by decide,by decide,by decide,by decide,fun no => absurd rfl no⟩

#print axioms reading
#print axioms start_indexed
#print axioms seen
#print axioms is_section
end bald_layout_bin_merge_finish.Files
