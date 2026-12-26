import DriverLayoutBundle

/-! A fixed image with one room per input contribution. The writer supplies
both coordinates of each piece. The loads come from the serialized ELF. -/
namespace LinkReference.Equivalence.DriverLoadPair
open SystemLink SystemLink.Meaning SystemLink.Stages Relr.Mapping

def keepAll : Section → Bool := fun _ => true

/-- For ordinary sections without pooling, link-order or constructor
groups, retain the writer's exact atom coordinates, even for NOBITS. -/
def project (p : Selection) (w : Layout) (rows : List Program) : LayoutResult :=
  let ids := placed p keepAll
  let parts := ids.map (LayoutPart.of p)
  let rooms := parts.map fun d =>
    {name := d.name, size := d.size, align := d.align, code := d.code,
     zero := d.zero, thread := d.thread, note := d.note, change := LayoutRooms.change d : LayoutRoom}
  let seats := ids.map fun i =>
    (⟨w.atoms[i]!,w.offsets[i]!,p.atoms[i]!.data.size⟩ : Stages.Place)
  {rooms := rooms.toArray, pieces := parts.zipIdx.map fun (d,k) => ⟨d,k,0⟩,
   seats := [], names := [],
   image := ⟨seats.toArray,rows.map DriverHeaderLoads.access,w.fileEnd,w.thread⟩}

/-- Convert a successful room mapping into the reader's first-hit
translation for every field inside an initialized piece. -/
theorem field {c : Case} {x : LayoutInput} {l : LayoutResult} {more : List (Nat × Nat)}
    {keep : Section → Bool} (laid : Laid c keep x l more)
    (shown : Shown c x.setting l.image) {s : Piece} (mem : s ∈ l.pieces)
    (init : s.zero = false) {i n : Nat} (inside : i < s.size) (fit : i+n ≤ s.size) :
    ∃ p, l.image.places[s.room]? = some p ∧
      c.near (l.address s+i) n = some (p.offset+s.offset+i) := by
  obtain ⟨r,p,room,seat,addr,bound,_,zero⟩ := laid.within mem (by omega)
  have nz : r.zero = false := Bool.eq_false_iff.mpr fun h =>
    Bool.false_ne_true (init.symm.trans (zero h))
  have solid : (r,p) ∈ l.image.solid l.rooms := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_iff_getElem?.mpr ⟨s.room,?_⟩,?_⟩
    · unfold LayoutImage.all
      rw [List.getElem?_zip_eq_some]
      exact ⟨by simpa using room,by simpa using seat⟩
    · simp [LayoutRoom.ghost,nz,show p.size ≠ 0 by omega]
  have mapped := (LayoutImage.Good.part laid.image).2.2.2.1
  have h := List.all_eq_true.mp mapped (r,p) solid
  simp only [nz,Bool.false_or,List.any_eq_true] at h
  obtain ⟨⟨seg,f,a⟩,load,stored⟩ := h
  obtain ⟨head,kind⟩ := LayoutImage.mem_loads.mp load
  have segments : seg ∈ c.view.segments := by
    rw [shown.segments]
    exact List.mem_map.mpr ⟨_,head,rfl⟩
  simp only [LayoutImage.stored,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at stored
  refine ⟨p,seat,?_⟩
  apply (certified_iff c.file.read.layout).mpr
  refine ⟨seg,segments,kind,by omega,by omega,by omega,?_⟩
  unfold translate
  omega

#print axioms field
end LinkReference.Equivalence.DriverLoadPair
