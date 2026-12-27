import OutputImageEdits

/-! Production image edit predicates. A53 recording is independent of both. -/
open Aeneas Aeneas.Std Result bald_output_image_edits
namespace DriverImageEdits

theorem any_exact (e : ImageEdits) :
    e.any = ok (e.rewrite_endbr || e.arm_exidx || e.arm_be8) := by
  rcases e with ⟨_, a, b, _⟩
  cases a <;> cases b <;> rfl

theorem outside_exact (e : ImageEdits) : e.outside_code = ok e.arm_be8 := by
  rfl

theorem disabled (record : Bool) :
    let e : ImageEdits := ⟨record, false, false, false⟩
    e.any = ok false ∧ e.outside_code = ok false := by
  exact ⟨rfl, rfl⟩

#print axioms any_exact
#print axioms outside_exact
#print axioms disabled

end DriverImageEdits
