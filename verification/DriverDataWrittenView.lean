import DriverDataWrittenImage
import VerifiedSparseNumber

/-! Read back the sparse output through the reference loader. -/
namespace LinkReference.Equivalence.DriverGnuDomain.DataWritten
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate SystemLink.Meaning
open DataSplit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

open SparseFile

section
-- Encode each write once. The candidate supplies only numerals.
-- Both the block sums and all 64 byte comparisons per block
-- are checked against the writes in their original order.
reach digits_eq checks_eq bound from VerifiedSparseNumber in VerifiedSparseNumber
private def pieces : {x : Nat × List (Nat × ByteArray) // own = paint x.1 x.2} := ⟨(_,_),rfl⟩
computed encodedWrites : List (Nat × Nat × Nat) := VerifiedSparseNumber.compress pieces.1.2
computed candidate : Nat := VerifiedSparseNumber.pack encodedWrites

-- Check the reduced right side against the original goal by definitional equality.
open Lean Elab Tactic Meta in
local elab "check_block " e:term : tactic => withMainContext do
  let g ← getMainGoal
  let proof ← elabTerm e none
  let name ← mkAuxLemma [] (← g.getType) proof
  g.assign (mkConst name)

open Lean Elab Command in
local elab_rules : command
  | `(computed $x:ident : Nat := part $i:num) => do
    let .lit (.natVal n) := (← getConstInfo ``candidate).value! | throwError "expected packed numeral"
    let v := (n >>> (512*i.getNat)) % 2^512
    let name := (← getCurrNamespace) ++ x.getId
    liftTermElabM do
      addDecl (.defnDecl {
        name, levelParams := [], type := mkConst ``Nat, value := mkRawNatLit v,
        hints := .abbrev, safety := .safe })
    let proof := mkIdent (x.getId.appendAfter "_is")
    let part := mkIdent `part
    elabCommand (← `(theorem $proof : $part $i = $x := by
      check_block (digits_eq encodedWrites_is (64*$i) _ bound)))
  | `(theorem $x:ident : Same $i:num := by decide +kernel) => do
    let whole := mkIdent `whole
    let same := mkIdent `Same
    elabCommand (← `(theorem $x : $same $i := by
      check_block (checks_eq encodedWrites_is (64*$i) $whole _ bound)))

numbered_file own 8544
end

evaluated viewed : ResultOf SystemLink.View := SystemLink.View.read file .x86 image.startup
noncomputable def viewOf : ResultOf SystemLink.View → SystemLink.View | .ok v => v | .error _ => {machine := .x86,kind := 0,start := 0,segments := [],access := [],physical := [],tags := [],interp := none,entries := [],sites := {},versions := [],optional := [],own := []}
evaluated view : SystemLink.View := viewOf viewed
theorem views : SystemLink.View.read file .x86 image.startup = .ok view := by rw [viewed_is,← view_is]; rfl
noncomputable def opened : File := ⟨file,view,(SystemLink.View.read_sound views).1,view.spans file,rfl⟩
theorem opensFile : File.open file image.startup = .ok opened := by
  unfold File.open
  split
  · rename_i v h
    cases views.symm.trans h; rfl
  · rename_i e h; cases views.symm.trans h
noncomputable def direct_ : Std.HashSet Nat := .ofList (System.named inputs fate.link)
attribute [cbv_opaque] direct_
theorem program_is : program = ⟨fate.options,fate.link,atoms.toArray,direct_,[]⟩ := rfl
evaluated places : SystemLink.Meaning.Places := ofLayout image ⟨fate.options,fate.link,atoms.toArray,direct_,[]⟩ view file
-- The program with all unwind records of its files, of which there are none.
evaluated grownAtoms : Array SystemLink.Atom := (Selection.grown ⟨fate.options,fate.link,atoms.toArray,direct_,[]⟩ []).atoms
noncomputable def case : Case := ⟨⟨fate.options,fate.link,grownAtoms,direct_,[]⟩,places,opened⟩
theorem case_is : (⟨program.grown [],places,opened⟩ : Case) = case := by
  have a : (program.grown []).atoms = grownAtoms := grownAtoms_is
  have : program.grown [] = ⟨fate.options,fate.link,grownAtoms,direct_,[]⟩ := by rw [← a]; rfl
  rw [this]; rfl

theorem opens_own : File.open own image.startup = .ok opened := by
  rw [← file_is]; exact opensFile

#print axioms opens_own

end LinkReference.Equivalence.DriverGnuDomain.DataWritten
