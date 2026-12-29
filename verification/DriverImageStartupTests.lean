import DriverImageStartup

/-! Boundary controls and a mutation of the actual check, independent
of how the successful writer laid out its loads. -/
namespace LinkReference.Equivalence.DriverImageStartup.Tests
open SystemLink.Meaning DriverPositiveExample

private def missing (dot : Nat) : Assignment :=
  ⟨fun _ => none,fun n => if n == ".init_array" then 4096 else 8192,none,dot⟩

example : (missing 17).iplt = some (24,24) ∧
    (missing (2^64 - 8)).iplt = some (2^64 - 8,2^64 - 8) ∧
    (missing (2^64 - 7)).iplt = none := by decide

example : (missing 17).array ".init_array" = (4096,4096) ∧
    (missing 17).array ".fini_array" = (8192,8192) ∧
    {missing 17 with byName := fun _ => some ⟨64,0⟩}.array ".init_array" = (64,64) := by
  decide

example : {missing 17 with ifunc := some (some ⟨64,24⟩)}.iplt = some (64,88) := by decide

/-- An extra generated pointer is incompatible with the native host list. -/
example {a : Assignment} (row : a.byName ".init_array" = some ⟨64,8⟩) : ¬ Nonempty (Hosts a) := by
  rintro ⟨h⟩
  have no := h.absent.2 ("init_array",25,27) (by decide)
  cases row.symm.trans no

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- A mismatched recorded pair fails the real predicate on any opened
writer file, even though neither input object contains a constructor. -/
theorem mismatch (f : File) (w : SystemLink.Meaning.Places) {x y : Nat}
    (left : w.edge["__init_array_start"]? = some x)
    (right : w.edge["__init_array_end"]? = some y) (ne : x ≠ y) :
    (⟨PC.program.grown [],w,f⟩ : Case).startsAndStops = false := by
  let z : Case := ⟨PC.program.grown [],w,f⟩
  have parts : z.parts (fun d => SystemLink.outputName d.name == "." ++ "init_array") = some [] := by
    unfold Case.parts
    have none_ : DriverCtorOrder.inputs z "init_array" = [] :=
      noInputs w f ("init_array",25,27) (by decide)
    unfold DriverCtorOrder.inputs at none_
    rw [none_]
    simp
  change z.startsAndStops = false
  rw [Case.startsAndStops,List.all_eq_false]
  refine ⟨("init_array",25,27),by decide,?_⟩
  dsimp only
  rw [parts]
  have l : z.places.edge[s!"__{("init_array" : String)}_start"]? = some x := left
  have r : z.places.edge[s!"__{("init_array" : String)}_end"]? = some y := right
  simp only [l,r,Case.fills,List.foldl_nil,beq_iff_eq,Option.some.injEq,
    Bool.and_eq_true,ne,and_false,not_false_eq_true]

#print axioms mismatch
end LinkReference.Equivalence.DriverImageStartup.Tests
