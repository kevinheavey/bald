import BinRooms
import ArrangeWitness

/-! The assumptions of `BinRooms`, `RoomNames` and `LayoutContents` hold together. `ArrangeWitness` has the link: `ld -static` with two objects that have `.text`, `.data` and `.bss`.
Here the later steps add what a program needs that also copies a variable of 20 bytes from a library, aligned to 32: the copy at the start of `.bss`, and a `.got`. -/
open Aeneas Aeneas.Std Result
namespace RoomsExample
open bald_layout_bin_serial
open ArrangeWitness (all last laid means all_loaded meant output text data zeros letters)
open StoreInput StoreLink BinRooms LayoutContents
open LayoutPlaces (Use rooms)
open SystemLink.Stages (Piece)

/-- The sections after all steps. The input of `.bss` stands behind the copy. -/
def before : List Out := [output text 6#u64 1#u32 1#u64 2#u64,output data 3#u64 1#u32 1#u64 2#u64,output zeros 3#u64 8#u32 32#u64 21#u64,output (letters ".got") 3#u64 1#u32 8#u64 8#u64]
def front (k : Nat) : Nat := if k = 2 then 20 else 0
def stop (k : Nat) : Nat := if k = 2 then 1 else 2

theorem example_step : SectionCourse.Step (secs last stop) (before.map out) front [LinkReserved.ascii ".got"] := by
  constructor
  · intro k s h
    match k with
    | 0 => cases h; exact ⟨_,rfl,rfl,by decide,by decide,by decide,by decide,by decide,by decide⟩
    | 1 => cases h; exact ⟨_,rfl,rfl,by decide,by decide,by decide,by decide,by decide,by decide⟩
    | 2 => cases h; exact ⟨_,rfl,rfl,by decide,by decide,by decide,by decide,by decide,by decide⟩
    | k+3 => cases h
  · intro k t le h
    match k with
    | 0 | 1 | 2 => exact absurd le (by decide)
    | 3 => cases h; exact List.mem_singleton.mpr (by decide)
    | k+4 => cases h

def mine (k : Nat) : List Place := all.filter (·.2.1 == k)

/-- Each section has its inputs, one after the other. -/
theorem packed (k : Nat) (s) (at_ : last.secs.val[k]? = some s) : ((mine k).map (·.2.2),stop k) = RunPacking.pack 0 ((mine k).map (·.1.item)) := by
  have := linked laid k s at_
  rw [show stop k = s.size.val from ?_]; exact this
  match k with
  | 0 | 1 | 2 => cases at_; rfl
  | k+3 => cases at_

theorem example_filled {uses : Nat → Use} : Finished id (rooms uses before) last all mine front :=
  stepped laid (fun m mm => means m mm (all_loaded m mm)) example_step (fun _ => .refl _) packed

/-- What the claim says of an input. -/
def piece (m : Place) : Piece := {(default : Piece) with room := m.2.1,offset := front m.2.1 + m.2.2,size := m.1.room.val,align := m.1.align.val}

/-- **The contents of the rooms are packed**, those of `.bss` behind the copy. -/
theorem example_contents {uses : Nat → Use} : ∃ (mine' : Nat → List Piece) (front' : Nat → Nat), SystemLink.Stages.LayoutRooms.Packed (rooms uses before) (all.map piece) mine' front' ∧ front' 2 = 20 := by
  obtain ⟨m,f,p,e⟩ := LayoutContents.packed laid (example_filled (uses := uses)) (piece := piece) fun _ _ => ⟨rfl,rfl,rfl,rfl⟩
  exact ⟨m,f,p,(e 2 (by decide)).2⟩

/-- **No section is called `.plt`**, so Bald can make one. -/
theorem no_plt : ((before.map out).any fun s => s.name == LinkReserved.ascii ".plt") = false := by
  refine List.any_eq_false.mpr ?_
  suffices ∀ s ∈ before.map out, s.name ≠ LinkReserved.ascii ".plt" from fun s m => by simpa using this s m
  have other : ∀ m ∈ all, m.1.called.val.map (·.val) ≠ LinkReference.Named.outputName (LinkReserved.ascii ".plt") := by decide +kernel
  exact free laid means (by decide) (fun m mm on e => other m mm (by rw [← e]; exact (means m mm on).title)) (fun m mm off => absurd (all_loaded m mm) off) example_step (by decide)

/-- **The rooms have the kinds of their sections**: `.bss` gets no bytes in the file, and the program can write it. -/
theorem example_kinds : ∃ r, (rooms (fun j => {change := if j = 0 then .never else .always}) before)[2]? = some r ∧
    Styled r (ArrangeWitness.binned zeros 3#u64 8#u32 1#u64) ((all.filter (·.2.1 == 2)).map piece) := by
  refine styled laid (fun m mm => means m mm (all_loaded m mm)) (later laid example_step) (fun k s at_ => ⟨rfl,fun p mp => ?_⟩) 2 _ rfl
  have named : ∀ p ∈ all.map piece, SystemLink.Stages.LayoutRooms.change {p.toLayoutPart with writes := true} = .always := by decide +kernel
  have inside : p ∈ all.map piece := (List.filter_sublist.map piece).subset mp
  match k with
  | 0 => cases at_; rfl
  | 1 | 2 => cases at_; exact (named p inside).symm
  | k+3 => cases at_

#print axioms example_step
#print axioms example_filled
#print axioms example_contents
#print axioms no_plt
#print axioms example_kinds
end RoomsExample
