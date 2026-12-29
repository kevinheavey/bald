import DriverImageRoutines

namespace LinkReference.Equivalence.DriverImageRoutines.Tests
open SystemLink.Meaning DriverPositiveExample

variable {b : ByteArray} {w : SystemLink.Meaning.Places} {f : File}

-- Image.empty guarantees a real read for the universally quantified field.
-- Both exact spellings disappear even if no base lookup succeeds.
theorem opened (headers : DriverOpenStatic.Headers b) {a : Nat}
    (empty : w.startup = some (a,a)) :
    ∃ file, File.open b w.startup = .ok file ∧ file.bytes = b ∧
      let c := Case.mk (PC.program.grown []) w file
      c.parts (·.name == ".init") = some [] ∧ c.parts (·.name == ".fini") = some [] ∧
        c.routines = true := by
  obtain ⟨file,read,bytes,_⟩ := headers.opened a
  rw [← empty] at read
  have clean := pair (extra := []) rfl
  exact ⟨file,read,bytes,DriverNoRoutines.parts_empty clean (by decide),
    DriverNoRoutines.parts_empty clean (by decide),routines rfl headers read⟩

-- An absent startup argument cannot silently select the dynamic path.
theorem noStartup (headers : DriverOpenStatic.Headers b) (missing : w.startup = none) :
    File.open b w.startup ≠ .ok f := by
  intro read
  have someRange := direct headers read
  rw [missing] at someRange
  contradiction

-- Missing placement for either nonempty routine is a failed lookup,
-- distinct from a successful search with no matching contributions.
theorem unplaced (c : Case) (bad : c.parts (·.name == ".init") = none ∨
    c.parts (·.name == ".fini") = none) : c.routines = false := by
  rcases bad with h | h <;>
    simp only [Case.routines,List.all_cons,h,Bool.false_and,Bool.and_false]

#print axioms opened
#print axioms noStartup
#print axioms unplaced
end LinkReference.Equivalence.DriverImageRoutines.Tests
