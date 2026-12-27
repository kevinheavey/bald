/-! The observation consumed by the two direct refusal prefixes. Each file
retains one flag word per section, including section zero and discarded
sections. The prepass itself is outside this observation. -/
namespace LinkReference.Equivalence.DriverEarlyClassify

structure Input where
  sections : List Nat

def count (us : List Input) : Nat :=
  (us.map fun file => file.sections.length).sum

-- The projection through the call, checked by DriverEarlyClassifyMir.py.
def force (icf : Bool) (us : List Input) : Bool :=
  icf && us.any fun file => file.sections.any fun flags => flags &&& 18 == 18

def preLayout (PreClass : Type) (enabled late icf : Bool) (us : List Input)
    (call : Bool → Option (Option PreClass)) : Option (Option PreClass) :=
  if !enabled || late then some none else call (force icf us)

theorem force_iff (icf : Bool) (us : List Input) :
    force icf us = true ↔ icf = true ∧
      ∃ file ∈ us, ∃ flags ∈ file.sections, flags &&& 18 = 18 := by
  simp [force]

/-- Partial projection onto the successful skip edge. An absent observation
outside the domain says nothing about success or error of the parallel work.
The implementation theorem proves the exact domain on representable totals. -/
def classify (PreClass : Type) (icf : Bool) (us : List Input) : Option (Option PreClass) :=
  if force icf us = false ∧ count us < 8192 then some none else none

theorem early (PreClass : Type) (us : List Input) (small : count us < 8192) :
    classify PreClass false us = some none := by
  simp [classify, force, small]

theorem skip_iff (PreClass : Type) (icf : Bool) (us : List Input) :
    classify PreClass icf us = some none ↔
      count us < 8192 ∧ (icf = true → ∀ file ∈ us, ∀ flags ∈ file.sections, flags &&& 18 ≠ 18) := by
  simp [classify, Bool.eq_false_iff, force_iff, and_comm]

theorem bypass (P : Type) (enabled late icf : Bool) (us : List Input)
    (call : Bool → Option (Option P)) (stop : enabled = false ∨ late = true) :
    preLayout P enabled late icf us call = some none := by
  rcases stop with h | h <;> simp [preLayout, h]

theorem forcedSection :
    force true [⟨[2,16]⟩] = false ∧ force true [⟨[2]⟩,⟨[0,19]⟩] = true ∧
    force false [⟨[18]⟩] = false := by decide

#print axioms bypass
#print axioms forcedSection
#print axioms force_iff
#print axioms early
#print axioms skip_iff

end LinkReference.Equivalence.DriverEarlyClassify
