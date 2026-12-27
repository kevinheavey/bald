import DriverHeaderNoteLayout
import DriverNoteCopy
import DriverNoteCopyControl
import OutputContent

/-! Evaluate the note operands of the normal MIR projection. The two
crates translate MetadataSection and SectionValue separately. Transport
the section ID and payload verbatim across these nominal types. -/
namespace DriverNoteCopy
open Aeneas Aeneas.Std Result DriverHeaderNote bald_output_notes
open LinkReference.Equivalence DriverGnuDomain BaldStage
open Control_bald_output_content

abbrev Metadata := bald_output_header_layout.bald_layout_types.MetadataSection

def field {T U : Type} (m : Option (Metadata T)) (f : T → U) :
    Result (Option (SectionValue U)) := do
  let borrowed ← core.option.Option.as_ref m
  let projected ← bald_output_content.note
    (T := T) (U := U) (T3 := Unit) ⟨fun _ v => ok (f v)⟩
    (borrowed.map fun v => ⟨v.section,v.value⟩) ()
  ok (projected.map fun v => ⟨v.section,v.value⟩)

theorem transfer {T U : Type} (m : Option (Metadata T)) (f : T → U) :
    ∃ y, field m f = ok y ∧ y.isSome = m.isSome ∧
      y = m.map (fun v => ⟨v.section,f v.value⟩) := by
  cases m <;> refine ⟨_,?_,rfl,rfl⟩ <;>
    simp [field,core.option.Option.as_ref,bald_output_content.note,core.option.Option.map,
      bald_output_content.note.closure.Insts.CoreOpsFunctionFnOnceTupleShared0MetadataSectionSectionValue.call_once,
      bald_output_content.bald_output_notes.SectionValue.new]

private def sectionOf (s : bald_output_header_layout.bald_layout_merge_types.OutputSection) :
    NoteBytes.Section :=
  ⟨s.name,s.flags,s.sh_type,s.script_command,s.align,s.size,s.entsize,s.addr,s.lma,s.offset,
    s.rank,s.mbind_node,s.inputs,s.script_name_primary,s.backend_metadata,s.script_input_policy⟩

private def retype {T U : Type} (f : T → U) (s : Slice T) : Slice U :=
  .from (s.val.map f) (by rw [List.length_map]; exact s.property)

variable {δ : Type} [bald_output_header_layout.Foreign δ]

abbrev Property := bald_output_header_layout.bald_layout_records.GnuProperty (σ := δ)
abbrev BuildId := bald_output_header_layout.bald_args_elf.BuildId

/-- Decode typed inputs from the extracted aggregate. The attributes
and package share a Rust type, so select between them by provenance.
An unrecognized operand yields no decoding, distinct from a Rust error. -/
def evaluate (t : Aeneas.Control.Data.Table) (a : Layout (δ := δ))
    (property : Property (δ := δ) → NoteBytes.Property) (size : BuildId → Usize)
    (x86 : a.target.arch = .X86_64) : Option (Result NoteLayout) := do
  let byteInput := fun s => match s with
    | "&(*_17).package" => some a.metadata.package
    | "&(*_17).riscv_attributes" => some a.metadata.riscv_attributes
    | _ => none
  let "&(*_17).gnu_property" ← Control.origin t 2 9 | none
  let attributes ← byteInput (← Control.origin t 3 11)
  let package ← byteInput (← Control.origin t 4 13)
  let "&(*_17).memtag" ← Control.origin t 5 15 | none
  let "&(*_17).build_id" ← Control.origin t 6 17 | none
  return (do
    let props ← field a.metadata.gnu_property (fun v => retype property v.deref)
    let attrs ← field attributes alloc.vec.Vec.deref
    let pkg ← field package alloc.vec.Vec.deref
    let tag ← field a.metadata.memtag id
    let bid ← field a.metadata.build_id size
    let arch : bald_elf_types.Arch := match a.target.arch, x86 with
      | .X86_64, _ => .X86_64
    ok ⟨a.target.lld,retype sectionOf a.sections.outsecs.deref,props,attrs,pkg,tag,bid,arch⟩)

abbrev fromLayout := evaluate (δ := δ) data_fn_project

theorem copy (a : Layout (δ := δ)) (property size) (x86 : a.target.arch = .X86_64) :
    ∃ l, fromLayout a property size x86 = some (ok l) ∧ DriverHeaderNote.Copy a l ∧
      l.lld = a.target.lld ∧ l.outsecs.val = a.sections.outsecs.val.map sectionOf := by
  obtain ⟨_,rp,hp,_⟩ := transfer a.metadata.gnu_property (fun v => retype property v.deref)
  obtain ⟨_,ra,ha,_⟩ := transfer a.metadata.riscv_attributes alloc.vec.Vec.deref
  obtain ⟨_,rj,hj,_⟩ := transfer a.metadata.package alloc.vec.Vec.deref
  obtain ⟨_,rt,ht,_⟩ := transfer a.metadata.memtag id
  obtain ⟨_,rb,hb,_⟩ := transfer a.metadata.build_id size
  obtain ⟨o1,o2,o3,o4,o5⟩ := Control.sources
  simp only [fromLayout,evaluate,o1,o2,o3,o4,o5,Option.bind_eq_bind,Option.bind,
    pure,rp,ra,rj,rt,rb,bind_ok]
  refine ⟨_,rfl,⟨?_,hp,ha,hj,ht,hb⟩,rfl,?_⟩
  · intro; dsimp only; split; rfl
  · simp [retype,alloc.vec.Vec.deref]

variable {μ : Type} [bald_output_apply_types.Foreign μ] (σ : Type) [Foreign σ]

/-- The named MIR path and its functional calls at the reached writer.
The image is the one after veneers. No success hypothesis about the
projection, notes, copying or the state of this image. -/
theorem reached {disk args} {p : BaldStage.Program μ} {a : Layout (δ := δ)}
    (domain : Domain disk args) (reads : DirectReads p)
    (opts : p.settings.finish.buildId = none ∧ p.settings.finish.package = none)
    (src : Sources args p a) (property size) (out : Image) :
    Control.path fn_project data_fn_project = some Control.operands ∧ Control.Handoff ∧
    ∃ l, fromLayout a property size src.arch = some (ok l) ∧ DriverHeaderNote.Copy a l ∧
      Ordinary l ∧ l.build_id = none ∧
      write_notes (σ := σ) out l a.sections.linker_contents.deref = ok out := by
  obtain ⟨l,run,linked,_⟩ := copy a property size src.arch
  obtain ⟨ordinary,off⟩ := fields domain reads opts src linked
  exact ⟨Control.projection,Control.handoff,l,run,linked,ordinary,off,unchanged σ _ _ ordinary off⟩

#print axioms transfer
#print axioms copy
#print axioms reached
end DriverNoteCopy
