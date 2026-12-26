import DriverGrowthChoice

/-! Exercise the two independent reasons growth can change the selection.
Both runs go through choose. The unused data and the frame terminator are
in the input even when their sections disappear from the live atoms. -/
namespace LinkReference.Equivalence.DriverGrowthChoice.Controls
open SystemLink SystemLink.Meaning SystemLink.Stages
open DriverNoGrowth (position)

private def obj (frame : Bool) : ObjectFile := { (default : ObjectFile) with
  path := "input.o", machine := .x86
  sections := #[default,⟨1,".text",1,6,1,1,0,0,⟨#[0xc3]⟩,#[]⟩,
    ⟨2,".data",1,3,1,1,0,0,⟨#[7]⟩,#[]⟩] ++
    if frame then #[⟨3,".eh_frame",1,2,4,4,0,0,⟨#[0,0,0,0]⟩,#[]⟩] else #[]
  symbols := #[default,⟨"_start",1,2,0,.inside 1,0,1,0⟩] }

private def report : Chosen :=
  { kept := .ofList [(("input.o",0),1),(("input.o",0),2),(("input.o",0),3)] }

private def check (gc frame : Bool) : Bool :=
  match Chosen.choose {fixed := true, gc} [.object (obj frame)] [0] with
  | .error _ => false
  | .ok p =>
    let extra := report.extra p
    let q := p.grown extra
    p.options.gc == gc && extra == (if gc then [(0,2)] else []) &&
      p.allows extra && !p.allows [(0,1)] &&
      p.atoms.map position == (if gc then #[(0,1)] else #[(0,1),(0,2)]) &&
      q.atoms.map position == (if frame then #[(0,1),(0,2),(0,3)] else #[(0,1),(0,2)])

#guard check false false
#guard check true false
#guard check false true

#print axioms selectedFor
#print axioms extension
#print axioms same
#print axioms Same.atoms
#print axioms Same.kept_iff
#print axioms Same.uses
#print axioms Same.enough
#print axioms Same.all_kept
#print axioms Same.all_uses
#print axioms Same.all_enough
#print axioms ready_of_lacking

end LinkReference.Equivalence.DriverGrowthChoice.Controls
