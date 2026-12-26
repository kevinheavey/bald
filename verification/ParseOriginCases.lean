import ParseOrigin

namespace ParseOrigin

-- Success witnesses use literal words independent of the supplied encoder.
example : direct (some 7) false 0xffffffff = some (7, ⟨0, 0xffffffff, 0⟩) := by decide
example : direct (some 7) true 9 = some (7, ⟨0x80000000, 9, 0⟩) := by decide
example : eager (some 7) true 0x7fffffff 1 = some (7, ⟨0xffffffff, 1, 0⟩) := by decide
example : eager (some 7) false 6 71 = some (7, ⟨6, 71, 0⟩) := by decide
example : eager (some 7) false 0x80000000 1 = none := by decide
example : direct (none : Option Nat) true 9 = none := by decide
example : direct (some 7) true 9 ≠ some (7, ⟨0, 9, 0⟩) := by decide
example : eager (some 7) false 6 71 ≠ some (7, ⟨6, 6, 0⟩) := by decide

example : archiveMember (some 7) false "é(x).a" 71 = some (7, ⟨7, 71, 0⟩) := by decide

#print axioms archive_origin
#print axioms eager_exact
#print axioms direct_exact
#print axioms direct_origin
#print axioms member_origin
#print axioms member_length

end ParseOrigin
