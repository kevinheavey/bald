import LayoutKinds
import RoomNames
import ArrangeWitness

/-! The theorems about the sections of the binners say something about a real link: that of `ArrangeWitness`, `ld -static` with two objects that have `.text`, `.data` and `.bss`. -/
open Aeneas Aeneas.Std Result
namespace LaidExample
open bald_layout_bin_serial
open ArrangeWitness (all last laid means all_loaded meant)
open StoreInput StoreLink BinRows LayoutContents
open SystemLink.Stages (LayoutRoom Piece)

/-- No section is called `.got`, so Bald can make one. -/
theorem example_unclaimed : (last.secs.val.any fun s => bytes s.name == LinkReserved.ascii ".got") = false := by
  have other : ∀ m ∈ all, bytes m.1.called ≠ LinkReference.Named.outputName (LinkReserved.ascii ".got") := by decide +kernel
  refine List.any_eq_false.mpr fun s ms => ?_
  obtain ⟨k,at_⟩ := List.mem_iff_getElem?.mp ms
  have := RoomNames.unclaimed laid means (t := ".got") (by decide) (fun m mm on e => other m mm (by rw [← e]; exact (means m mm on).title)) (fun m mm off => absurd (all_loaded m mm) off) at_
  simpa using this

/-- The rooms of these sections. -/
def rooms : Array LayoutRoom := #[
  {(default : LayoutRoom) with «name» := ".text",size := 2,align := 1,code := true,change := .never},
  {(default : LayoutRoom) with «name» := ".data",size := 2,align := 1,change := .always},
  {(default : LayoutRoom) with «name» := ".bss",size := 1,align := 1,zero := true,change := .always}]

/-- What the claim says of an input. -/
def piece (m : Place) : Piece :=
  {file := 0,index := 0,named := true,«name» := if m.2.1 = 0 then ".text" else if m.2.1 = 1 then ".data" else ".bss",size := m.1.room.val,align := m.1.align.val,
    code := decide (m.2.1 = 0),writes := decide (m.2.1 ≠ 0),zero := decide (m.2.1 = 2),thread := false,note := false,room := m.2.1,offset := m.2.2}

def rows : List Row := all.map fun m => (m,piece m)
theorem rows_all : rows.map (·.1) = all := rfl

theorem example_finished : Finished id rooms last rows fun k => rows.filter (·.1.2.1 == k) where
  sorted _ := .refl _
  packed k s at_ := by
    have := (laid.holds k s at_).packed
    match k with
    | 0 | 1 | 2 => cases at_; exact ⟨_,rfl,_,Nat.le_refl _,_,this,rfl⟩
    | k+3 => cases at_
  align k s r at_ is := by
    match k with
    | 0 | 1 | 2 => cases at_; cases is; decide
    | k+3 => cases at_
  start _ _ _ := Nat.dvd_zero _
  one _ _ _ _ e := e

/-- The inputs of each section are packed. -/
theorem example_packed : ∃ (mine : Nat → List Piece) (front : Nat → Nat), SystemLink.Stages.LayoutRooms.Packed rooms (rows.map (·.2)) mine front ∧ (mine 0).map (·.offset) = [0,1] := by
  obtain ⟨m,f,p,e⟩ := LayoutContents.packed (all := rows) laid example_finished fun m mm => by
    obtain ⟨m,-,rfl⟩ := List.mem_map.mp mm
    exact ⟨rfl,rfl,rfl⟩
  exact ⟨m,f,p,by rw [show m 0 = _ from (e 0 (by decide)).1]; rfl⟩

open ArrangeWitness (p0 p1 p2 p3 p4 ghost noteless places) in
/-- What the claim says of the inputs is what the reference says of them. -/
theorem example_tells : ∀ m ∈ all, Tells (piece m) (meant m) := by
  have tells {m : Place} {p : LinkObjects.Part} {s} (has : ArrangeWitness.Has p s) (note : p.note = false) (c : (piece m).code = s.flags.testBit 2) (w : (piece m).writes = s.flags.testBit 0)
      (z : (piece m).zero = s.zero) (t : false = s.flags.testBit 10) : Tells (piece m) p := by
    obtain ⟨_,_,flags,_,_,zero,_⟩ := has
    exact ⟨by rw [flags]; exact c,by rw [flags]; exact w,by rw [zero]; exact z,by rw [flags]; exact t,by rw [note]; rfl⟩
  exact places (tells p0 (noteless 0 (by decide)) rfl rfl rfl rfl) (tells p1 (noteless 1 (by decide)) rfl rfl rfl rfl) (tells p2 (noteless 2 (by decide)) rfl rfl rfl rfl)
    (tells p3 (noteless 3 (by decide)) rfl rfl rfl rfl) (tells p4 (noteless 4 (by decide)) rfl rfl rfl rfl) (tells ghost (noteless 2 (by decide)) rfl rfl rfl rfl)

/-- The empty `.bss` of the second object is in a room of its kind. -/
theorem example_toned : ∃ r, rooms[2]? = some r ∧ SystemLink.Stages.LayoutRooms.Toned (rows.map (·.2)) (piece all[5]) r := by
  have T := example_tells
  have inside {m : Row} (mm : m ∈ rows) : m.1 ∈ all ∧ m.2 = piece m.1 := by
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp mm
    exact ⟨mx,rfl⟩
  show ∃ r, rooms[(piece all[5]).room]? = some r ∧ _
  refine toned (all := rows) (at_ := id) (rooms := rooms) laid (fun m mm => means m.1 (inside mm).1 (all_loaded m.1 (inside mm).1)) (fun m mm => by rw [(inside mm).2]; exact T _ (inside mm).1)
    ⟨?_,fun a ma b mb e => ?_,fun a ma n => ?_⟩ (fun m mm => by rw [(inside mm).2]; rfl) (fun k s at_ => ?_) (piece all[5]) (List.mem_map_of_mem (List.mem_map_of_mem (List.getElem_mem (by decide))))
  · decide +kernel
  · rw [← (T _ (inside ma).1).thread,← (T _ (inside mb).1).thread]; rfl
  · rw [← (T _ (inside ma).1).note] at n; cases n
  · have named : ∀ p ∈ rows.map (·.2), SystemLink.Stages.LayoutRooms.change {p.toLayoutPart with writes := true} = .always := by decide +kernel
    have among : ∀ p ∈ (rows.filter (·.1.2.1 == k)).map (·.2), p ∈ rows.map (·.2) := fun p mp => (List.filter_sublist.map _).subset mp
    rcases k with _|_|_|k
    · cases at_; exact ⟨_,rfl,⟨fun _ => rfl,fun z => (by cases z),by decide,fun n => (by cases n),rfl,fun p mp => rfl⟩⟩
    · cases at_; exact ⟨_,rfl,⟨fun c => (by revert c; decide),fun z => (by cases z),by decide,fun n => (by cases n),rfl,fun p mp => (named p (among p mp)).symm⟩⟩
    · cases at_; exact ⟨_,rfl,⟨fun c => (by revert c; decide),fun _ => rfl,by decide,fun n => (by cases n),rfl,fun p mp => (named p (among p mp)).symm⟩⟩
    · cases at_

#print axioms example_toned
#print axioms example_unclaimed
#print axioms example_packed
end LaidExample
