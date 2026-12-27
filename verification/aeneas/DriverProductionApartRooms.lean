import DriverProductionApartLayout
import DriverProductionApartDirectory

/-! Convert section indices to writer rooms. Classification uses one byte
of the assigned section, so repeated section names are harmless. -/
open Aeneas Aeneas.Std
namespace DriverProductionApart
open DriverWriters DriverWriters.Separation LoadStage LayoutPlaces
open BaldStage (Zone inputZone frameZone)

def group (s : BaldStage.Sections) (k : Nat) : Group :=
  if k ∈ s.frames then .frames else if s.note = some k ∨ k ∈ s.metadata then .notes else .inputs

noncomputable def writer (s : BaldStage.Sections) (a : BaldStage.Addresses)
    (_ : SystemLink.Stages.LayoutRoom) (q : SystemLink.Stages.Place) : Group := by
  classical
  exact if h : ∃ k, Zone a k q.offset then group s h.choose else .inputs

namespace Output
variable {x : Output} {z n : Nat}

noncomputable def plan (x : Output) (z n : Nat) : Plan :=
  ⟨rooms (fun _ => {}) x.sections.outputs,x.image z,writer x.sections (x.atEnd z),x.base,n⟩

theorem Located.geometry (h : x.Located z) {t : Tail} (dir : Directory t x.base n) :
    x.base = DriverExtent.base (x.image z) (t.extra (x.dataEnd - z)) ∧
    DriverExtent.extent (x.image z) (t.extra (x.dataEnd - z)) = some n ∧
    (x.plan z n).Checked := by
  obtain ⟨_,placed⟩ := h.placed
  have le := placed.grows
  have split : x.base = DriverExtent.base (x.image z) (t.extra (x.dataEnd - z)) := by
    simp only [DriverExtent.base,image,Tail.extra,Nat.add_sub_of_le le,base]
  have size := dir.size_eq (u := x.dataEnd - z) (by simp [base])
  have extent : DriverExtent.extent (x.image z) (t.extra (x.dataEnd - z)) = some n := by
    unfold DriverExtent.extent
    simp only [← split,← size,dir.small,ite_true]
  have fit : z ≤ x.base := by unfold base; omega
  refine ⟨split,extent,LayoutPlaces.files h.sited h.drawn ?_,fun _ _ => h.checked.fits,
    h.checked.front,fit,?_⟩
  · change 64 + (x.image z).table.2 ≤ 64 + 56 * x.header.phnum.val
    rw [h.count]
  · change x.base ≤ n
    omega

/-- The whole assigned section is solid and initialized. A zero-length
section cannot witness a byte and never enters the classifier. -/
theorem Located.room (h : x.Located z) {k i : Nat} (byte : Zone (x.atEnd z) k i) :
    (x.plan z n).Room (group x.sections k) i := by
  obtain ⟨o,at_,stored,bits,lo,hi⟩ := byte
  have alloc : o.flags.val.testBit 1 := by
    have e := Nat.and_two_pow o.flags.val 1
    simp only [Nat.reducePow] at e
    by_contra no
    simp [e,no] at bits
  have pos : 0 < o.size.val := by omega
  obtain ⟨u,get⟩ : ∃ u, x.sections.outputs[k]? = some u :=
    ⟨_,List.getElem?_eq_getElem (by rw [← h.sited.same.1]; exact (List.getElem?_eq_some_iff.mp at_).1)⟩
  obtain ⟨flags,ty,-⟩ := h.sited.same.2 k u o get at_
  let r := LayoutPlaces.room {} u
  have init : r.zero = false := by simp [r,LayoutPlaces.room,← flags,← ty,alloc,stored]
  have atRoom : ((x.image z).all (rooms (fun _ => {}) x.sections.outputs))[k]? = some (r,place o) := by
    unfold SystemLink.Stages.LayoutImage.all rooms
    rw [List.getElem?_zip_eq_some,h.drawn.places]
    simp [List.getElem?_mapIdx,get,at_,r]
  have start : Zone (x.atEnd z) k o.offset.val := ⟨o,at_,stored,bits,le_rfl,by omega⟩
  have ex : ∃ j, Zone (x.atEnd z) j o.offset.val := ⟨k,start⟩
  have same : ex.choose = k := by
    by_contra ne
    exact (h.sited.files k _ start).2.2 ex.choose ne ex.choose_spec
  refine ⟨r,place o,List.mem_filter.mpr ⟨List.mem_of_getElem? atRoom,?_⟩,init,?_,?_,?_⟩
  · simp [place,alloc,SystemLink.Stages.LayoutRoom.ghost,init,Nat.ne_of_gt pos]
  · change writer x.sections (x.atEnd z) r (place o) = _
    simp only [place,alloc,ite_true]
    unfold writer
    rw [dite_eq_left ex,same]
  · simpa [place,alloc] using lo
  · simpa [place,alloc] using hi

theorem Located.rooms (h : x.Located z) : Rooms (x.plan z n) x.sections (x.atEnd z) where
  front := congrArg (64 + ·) h.count.symm
  finish := rfl
  inputs := by
    rintro i ⟨k,f,m,u,b⟩
    simpa [group,f,m,u] using h.room (n := n) b
  frames := by
    rintro i ⟨k,f,b⟩
    simpa [group,f] using h.room (n := n) b
  notes := by
    intro k note i b
    have no : k ∉ x.sections.frames := fun m => note.elim (h.distinct k m).1 (h.distinct k m).2
    simpa [group,no,note] using h.room (n := n) b

/-- Recover the interval of an unloaded output directly from its final
order lookup. FilePlaces.each runs forward from the previous vector. -/
theorem Located.unloaded (h : x.Located z) {j s}
    (at_ : FilePlaces.At (over DefaultCalls.filed x.last) x.order.slice j s)
    (off : ¬FilePlaces.Loaded s) :
    z ≤ FilePlaces.pos s ∧ FilePlaces.pos s + FilePlaces.room s ≤ x.dataEnd := by
  obtain ⟨earlier,placed⟩ := h.placed
  obtain ⟨id,f,g⟩ := at_
  have lt := (List.getElem?_eq_some_iff.mp g).1
  have eq := placed.others.1
  obtain ⟨v,atV⟩ : ∃ v, earlier.val[FilePlaces.number id]? = some v :=
    ⟨_,List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨w,atW,back,file⟩ := placed.each j v ⟨id,f,atV⟩
  obtain rfl : w = s := atW.same ⟨id,f,g⟩
  have no : ¬FilePlaces.Loaded v := by
    intro yes
    apply off
    have kept := back yes
    by_cases past : FilePlaces.Past z v
    · exact (FilePlaces.room_same (kept.2 past).1).2.mpr yes
    · rw [kept.1 past]; exact yes
  have got := file no
  rw [(FilePlaces.room_same got.same).1]
  exact got.within

#print axioms Located.geometry
#print axioms Located.room
#print axioms Located.rooms
#print axioms Located.unloaded
end Output
end DriverProductionApart
