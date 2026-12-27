import DriverHeaderTailProjection
import DriverNoteCopyPc
import Batteries.Tactic.OpenPrivate

/-! Identify the actual content operands before excluding any notes. -/
namespace DriverHeaderNotesBoth
open Aeneas Aeneas.Std Result HeaderHandover LoadStage
open DriverHeaderTail DriverNoteCopy
open private DriverNoteCopy.sectionOf DriverNoteCopy.retype from DriverNoteCopyProjection

variable {δ : Type} [bald_output_header_layout.Foreign δ] (l : Layout (σ := δ))

/-- Convert the foreign property records individually, in vector order.
Only this payload is claimed for arbitrary (possibly present) metadata. -/
def payload (property : Property (δ := δ) → NoteBytes.Property) (size : BuildId → Usize) :
    Payload δ := ⟨fun v => over property v.slice,size⟩

private theorem borrow {T : Type} (v : alloc.vec.Vec T) : v.deref = v.slice := by
  apply Slice.ext
  simp only [alloc.vec.Vec.deref,Slice.from_val,slice_val]

theorem linkerContents : l.sections.linker_contents.deref = own l := by
  exact borrow _

private theorem outputs :
    DriverNoteCopy.retype DriverNoteCopy.sectionOf l.sections.outsecs.deref =
      over asNote (sections l) := by
  apply Slice.ext
  simp only [DriverNoteCopy.retype,over,Slice.from_val,sectionValues,List.map_map,
    alloc.vec.Vec.deref]
  rfl

/-- This is equality of the two entire NoteLayouts, including payloads,
offsets and architecture. Neither an empty result nor Copy is assumed. -/
theorem projection (property size) (arch : l.target.arch = .X86_64) :
    fromLayout l property size arch = some (ok (notes l (payload property size))) := by
  obtain ⟨_,rp,_,rfl⟩ := transfer l.metadata.gnu_property
    (fun v => DriverNoteCopy.retype property v.deref)
  obtain ⟨_,ra,_,rfl⟩ := transfer l.metadata.riscv_attributes alloc.vec.Vec.deref
  obtain ⟨_,rj,_,rfl⟩ := transfer l.metadata.package alloc.vec.Vec.deref
  obtain ⟨_,rt,_,rfl⟩ := transfer l.metadata.memtag id
  obtain ⟨_,rb,_,rfl⟩ := transfer l.metadata.build_id size
  obtain ⟨o1,o2,o3,o4,o5⟩ := Control.sources
  simp only [fromLayout,evaluate,o1,o2,o3,o4,o5,Option.bind_eq_bind,Option.bind,
    pure,rp,ra,rj,rt,rb,bind_ok,outputs,notes,payload]
  split
  simp only [arch,arches,borrow]
  rfl

#print axioms linkerContents
#print axioms projection
end DriverHeaderNotesBoth
