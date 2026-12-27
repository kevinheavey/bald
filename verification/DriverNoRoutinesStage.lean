import DriverNoRoutines
import ClaimStages

/-! Remove just the startup routines conjunct from the contents stage. -/
namespace DriverNoRoutines
open SystemLink.Meaning LinkReference.Equivalence

theorem owned : owner "startup routines" = Stage.contents := by decide

theorem required {c : Case} (h : Delivers Stage.contents c) : c.routines = true :=
  h ("startup routines", c.routines) (by simp [Case.conditions]) owned

/-- All other conditions of this stage still have to be supplied. -/
theorem contents_iff (c : Case) : Delivers Stage.contents c ↔
    c.routines = true ∧
    ∀ x ∈ c.conditions, owner x.1 = Stage.contents → x.1 ≠ "startup routines" → x.2 = true := by
  constructor
  · exact fun h => ⟨required h, fun x mem own _ => h x mem own⟩
  rintro ⟨right, rest⟩ ⟨name, value⟩ mem own
  by_cases eq : name = "startup routines"
  · subst name
    simp [Case.conditions] at mem
    exact mem.trans right
  · exact rest _ mem own eq

theorem Checked.contents {c : Case} {b : ByteArray} (h : Checked c b) :
    Delivers Stage.contents c ↔
      ∀ x ∈ c.conditions, owner x.1 = Stage.contents → x.1 ≠ "startup routines" → x.2 = true := by
  simp only [contents_iff, h.absent.right, true_and]

end DriverNoRoutines
