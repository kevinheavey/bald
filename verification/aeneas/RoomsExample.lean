import BinRooms
import ArrangeWitness

/-! The assumptions of `BinRooms`, `RoomNames` and `LayoutContents` hold together. `ArrangeWitness` has the link: `ld -static` with two objects that have `.text`, `.data` and `.bss`.
Here the later steps add what a program needs that also copies a variable of 20 bytes from a library, aligned to 32: the copy at the start of `.bss`, and a `.got`.
A step also sorts `.data`: the input of the second object comes first, so both inputs get other offsets than the binners gave them. -/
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

/-- What the claim says of the inputs. The two of `.data` have changed places. -/
def piece (m : Place) : Piece :=
  {(default : Piece) with room := m.2.1,offset := front m.2.1 + (if m.2.1 = 1 then 1 - m.2.2 else m.2.2),size := m.1.room.val,align := m.1.align.val}
def rows : List Row := all.map fun m => (m,piece m)
/-- The final order in each section. -/
def mine (k : Nat) : List Row := if k = 1 then (rows.filter (·.1.2.1 == k)).reverse else rows.filter (·.1.2.1 == k)

theorem sorted (k : Nat) : (rows.filter (·.1.2.1 == k)).Perm (mine k) := by
  unfold mine
  split
  · exact (List.reverse_perm _).symm
  · exact .refl _

/-- The sort moved the inputs: the first one has the offset 1 now, and the binners had stored it at 0. -/
theorem example_moved : (mine 1).map (fun m => (m.1.2.2,m.2.offset)) = [(1,0),(0,1)] := by decide +kernel

/-- Each section has its inputs, one after the other. -/
theorem packed (k : Nat) (s) (at_ : last.secs.val[k]? = some s) : Stands (front k) (stop k) (mine k) := by
  match k with
  | 1 => exact ⟨[0,1],by decide +kernel,by decide +kernel⟩
  | 0 =>
    have := unsorted (all := rows) laid at_ (d := front 0) fun m mm e => by
      obtain ⟨m,-,rfl⟩ := List.mem_map.mp mm
      replace e : m.2.1 = 0 := e
      simp [piece,e]
    cases at_; exact this
  | 2 =>
    have := unsorted (all := rows) laid at_ (d := front 2) fun m mm e => by
      obtain ⟨m,-,rfl⟩ := List.mem_map.mp mm
      replace e : m.2.1 = 2 := e
      simp [piece,e]
    cases at_; exact this
  | k+3 => cases at_

theorem example_filled {uses : Nat → Use} : Finished id (rooms uses before) last rows mine front :=
  stepped (all := rows) laid (fun m mm => means m mm (all_loaded m mm)) example_step sorted packed

/-- **The contents of the rooms are packed**, those of `.bss` behind the copy and those of `.data` in their new order. -/
theorem example_contents {uses : Nat → Use} : ∃ (mine' : Nat → List Piece) (front' : Nat → Nat), SystemLink.Stages.LayoutRooms.Packed (rooms uses before) (rows.map (·.2)) mine' front' ∧ front' 2 = 20 := by
  obtain ⟨m,f,p,e⟩ := LayoutContents.packed (all := rows) laid (example_filled (uses := uses)) fun m mm => by
    obtain ⟨m,-,rfl⟩ := List.mem_map.mp mm
    exact ⟨rfl,rfl,rfl⟩
  exact ⟨m,f,p,(e 2 (by decide)).2⟩

/-- **No section is called `.plt`**, so Bald can make one. -/
theorem no_plt : ((before.map out).any fun s => s.name == LinkReserved.ascii ".plt") = false := by
  refine List.any_eq_false.mpr ?_
  suffices ∀ s ∈ before.map out, s.name ≠ LinkReserved.ascii ".plt" from fun s m => by simpa using this s m
  have other : ∀ m ∈ all, m.1.called.val.map (·.val) ≠ LinkReference.Named.outputName (LinkReserved.ascii ".plt") := by decide +kernel
  exact free laid means (by decide) (fun m mm on e => other m mm (by rw [← e]; exact (means m mm on).title)) (fun m mm off => absurd (all_loaded m mm) off) example_step (by decide)

/-- **The rooms have the kinds of their sections**: `.bss` gets no bytes in the file, and the program can write it. -/
theorem example_kinds : ∃ r, (rooms (fun j => {change := if j = 0 then .never else .always}) before)[2]? = some r ∧
    Styled r (ArrangeWitness.binned zeros 3#u64 8#u32 1#u64) ((rows.filter (·.1.2.1 == 2)).map (·.2)) := by
  refine styled (uses := fun j => {change := if j = 0 then .never else .always}) laid (fun m mm => means m mm (all_loaded m mm)) (later laid example_step) (mine := fun k => (rows.filter (·.1.2.1 == k)).map (·.2)) (fun k s at_ => ⟨rfl,fun p mp => ?_⟩) 2 _ rfl
  have named : ∀ p ∈ rows.map (·.2), SystemLink.Stages.LayoutRooms.change {p.toLayoutPart with writes := true} = .always := by decide +kernel
  have inside : p ∈ rows.map (·.2) := (List.filter_sublist.map _).subset mp
  match k with
  | 0 => cases at_; rfl
  | 1 | 2 => cases at_; exact (named p inside).symm
  | k+3 => cases at_

#print axioms example_step
#print axioms example_moved
#print axioms example_filled
#print axioms example_contents
#print axioms no_plt
#print axioms example_kinds
end RoomsExample
