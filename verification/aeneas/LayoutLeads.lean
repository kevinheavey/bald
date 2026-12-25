import LayoutNotes

/-! The tables that somebody finds by a program header. The image has them where the header writer says, so what is left of `LayoutHeaders.Leads` is
which sections the driver names. -/
open Aeneas Aeneas.Std Result
open Relr.Dynamic Relr.Dynamic.Place
namespace LayoutLeads
open LoadStage LayoutStage LayoutImages NoteStage bald_layout_note_groups
open LayoutHeaders (Leads leader)
open SystemLink.Stages (LayoutImage)
variable {l : bald_output_program_headers.ElfHeaderLayout} {a : BaldStage.Addresses} {rows : List HeaderRows.Phdr} {i : LayoutImage}
  {ss ss' : List Step.Section} {start : Nat} {order : Slice LoadBody.Id}

/-- The image has a loaded section at the place that the header writer reads. -/
theorem seated (W : Written l a rows i) {id : Std.U32} {x} (f : l.outsecs.val[id.val]? = some x) (on : x.flags.val.testBit 1) :
    i.places[id.val]? = some (LayoutHeaders.place x) := by
  rw [W.places,W.outputs]
  simp [f,LayoutPlaces.place,LayoutRows.out,on,LayoutHeaders.place]

/-- `lead` names the rooms that the driver names, those are loaded, and the note with the processor features lies in a PT_NOTE. -/
theorem leads (W : Written l a rows i) {lead : List (Nat × Nat)}
    (same : ∀ kind ∈ LayoutImage.leading, (lead.filter (·.1 == kind)).map (·.2) = (leader l kind).toList.map (·.val))
    (on : ∀ kind ∈ LayoutImage.leading, ∀ id, leader l kind = some id → ∀ x, l.outsecs.val[id.val]? = some x → x.flags.val.testBit 1)
    (noted : ∀ id, l.gnu_property_sec = some id → ∀ x, l.outsecs.val[id.val]? = some x → ∃ (j : Nat) (n : bald_layout_records.NoteSegment)
      (m : bald_output_program_headers.bald_layout_records.NoteSegment), l.note_segments.val[j]? = some m ∧ m.align = n.align ∧
        m.address.val ≤ x.addr.val ∧ x.addr.val + x.size.val ≤ m.address.val + m.size.val ∧ n.align = core.cmp.impls.OrdU64.max 8#u64 1#u64) : Leads l i lead where
  same := same
  seated := fun kind mem id is x f => seated W f (on kind mem id is x f)
  noted := fun id is x f => by
    obtain ⟨j,n,m,fm,al,lo,hi,eight⟩ := noted id is x f
    exact ⟨m,List.mem_of_getElem? fm,lo,hi,by rw [al,eight]; rfl⟩

#print axioms seated
#print axioms leads
end LayoutLeads
