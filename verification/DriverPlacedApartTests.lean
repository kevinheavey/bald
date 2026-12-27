import DriverPlacedApart
import DriverOpenStaticWitness

/-! Three two-byte inputs in the writable load of the static ELF witness.
The first two share a room. The third starts in the next room. -/
namespace SystemLink.Stages.DriverPlacedApart.Tests
open Meaning

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private def atom (file : Nat) : Atom :=
  ⟨file,{ (default : Contribution) with
    index := 1, name := ".data", kind := 1,
    flags := 3, align := 1, size := 2, data := ⟨#[0,0]⟩ }⟩

private def program : Selection :=
  { options := {fixed := true}, link := default, named := {0,1,2},
    atoms := #[atom 0,atom 1,atom 2] }

private def start := 0x4010b8

private def image (off next : Nat) : LayoutResult :=
  { rooms := #[{name := ".data", size := 4, align := 1, change := .always},
               {name := ".data", size := 2, align := 1, change := .always}]
    pieces := [⟨.of program 0,0,0⟩,⟨.of program 1,0,off⟩,⟨.of program 2,1,0⟩]
    seats := [], names := []
    image := { places := #[⟨start,184,4⟩,⟨start + next,188,2⟩],
               headers := [], finish := 192, pointer := 0 } }

private def sample (f : File) (off next : Nat) : Case :=
  ⟨program,{ base := Std.HashMap.ofList [((0,1),start),((1,1),start+off),((2,1),start+next)],
             startup := some (0x4000b8,0x4000b8) },f⟩

private def keep : Section → Bool := fun _ => true

private theorem good : Geometry (image 2 4) :=
  Geometry.ofChecks (extras := []) (by decide_cbv) (by decide_cbv) (by decide_cbv)
    (by decide_cbv) (by decide_cbv)

theorem adjacent : ∃ b f, File.open b (sample f 2 4).places.startup = .ok f ∧
    (sample f 2 4).present = [(0,start),(1,start+2),(2,start+4)] ∧
    Placed (sample f 2 4) keep (image 2 4) ∧ Geometry (image 2 4) ∧
    (sample f 2 4).conditions[2]? = some ("overlaps",true) := by
  obtain ⟨b,f,_,opened⟩ := DriverOpenStatic.Witness.opens
  have rows : (sample f 2 4).present = [(0,start),(1,start+2),(2,start+4)] := by
    simp only [Case.present,sample]
    decide_cbv
  have h : Placed (sample f 2 4) keep (image 2 4) := by
    refine ⟨by decide_cbv,?_⟩
    intro i a mem _ _
    rw [rows] at mem
    have eq : (image 2 4).rows program keep = [(0,start),(1,start+2),(2,start+4)] := by decide_cbv
    exact eq.symm ▸ mem
  refine ⟨b,f,opened,rows,h,good,?_⟩
  change some ("overlaps",(sample f 2 4).apart) = _
  rw [apart h good]

private def offsets (l : LayoutResult) := LayoutRooms.separate l.rooms l.pieces []
private def rooms (l : LayoutResult) :=
  LayoutImage.apart ((l.image.solid l.rooms).map fun (_,p) => (p.addr,p.size))

/-- Change one offset. Bounds and room separation still pass. -/
theorem withinRoom (f : File) :
    inside (image 1 4) = true ∧ rooms (image 1 4) = true ∧ offsets (image 1 4) = false ∧
    (sample f 1 4).apart = false := by
  simp only [Case.apart,Case.present,Case.data,sample]
  decide_cbv

/-- Move only the second room back one byte. -/
theorem acrossRooms (f : File) :
    inside (image 2 3) = true ∧ rooms (image 2 3) = false ∧ offsets (image 2 3) = true ∧
    (sample f 2 3).apart = false := by
  simp only [Case.apart,Case.present,Case.data,sample]
  decide_cbv

/-- Even with both separation checks, a piece can run past its room. -/
theorem pastEnd (f : File) :
    inside (image 3 4) = false ∧ rooms (image 3 4) = true ∧ offsets (image 3 4) = true ∧
    (sample f 3 4).apart = false := by
  simp only [Case.apart,Case.present,Case.data,sample]
  decide_cbv

/-- Correct room geometry cannot justify addresses from a different placement. -/
theorem wrongRow (f : File) : ¬ Placed (sample f 1 4) keep (image 2 4) := by
  intro h
  have bad := (withinRoom f).2.2.2
  rw [apart h good] at bad
  contradiction

#print axioms wrongRow
#print axioms adjacent
#print axioms withinRoom
#print axioms acrossRooms
#print axioms pastEnd
end SystemLink.Stages.DriverPlacedApart.Tests
