import DriverImageWalked

/-! Check that an omitted empty marker matters precisely when another
member of the same family is placed. Use the pair's two BSS keys. -/
namespace LinkReference.Equivalence.DriverImageWalked.Tests
open SystemLink SystemLink.Meaning DriverPositiveExample

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private noncomputable def marked (name : String) : Selection :=
  let marker := fun a : Atom => {a with data := {a.data with name}}
  { options := {}, link := default, atoms := #[marker PC.atoms[2]!,marker PC.atoms[5]!] }

private def one : Meaning.Places := {base := ({} : Std.HashMap Section Nat).insert (0,4) 4096}
private def both : Meaning.Places := {one with base := one.base.insert (1,3) 4096}

theorem markers (f : File) :
    (Case.mk (PC.program.grown []) one f).walked = true ∧
    ∀ name ∈ families,
      (Case.mk (marked name) {} f).walked = true ∧
      (Case.mk (marked name) one f).walked = false ∧
      (Case.mk (marked name) both f).walked = true := by
  refine ⟨ofAbsent (absent (extra := []) rfl) one f,?_⟩
  intro name mem
  simp only [families,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl <;>
    dsimp +instances only [Case.walked,Case.fills,Case.data,Case.link] <;> decide_cbv

#print axioms markers
end LinkReference.Equivalence.DriverImageWalked.Tests
