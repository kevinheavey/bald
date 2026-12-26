import DriverStages
import DriverFinishWriter

/-! The finish field of Completes for the actual driver pipeline. The
layout is available here through Ready, even though Calls.identify takes
only settings and the written file. Restrict the correspondence to those
reachable calls. No assumption about SystemLink.Meaning.File.open is used. -/
namespace LinkReference.Equivalence
open DriverFinish
variable {i : Between} {c : LinkRoutes.Calls i.types}
  {m : Meanings (LinkRoutes.Program i.types) i.Slots (i.Sections × i.Addresses)}

abbrev Request (i : Between) := i.Settings → (i.Sections × i.Addresses) → ByteArray → Option Note

/-- Remaining interface to bald-output. On these calls the driver passes
the filtered request to write_build_id, and the writer has supplied a
dedicated note when needed. Neither success nor a frame condition is a
premise. In particular a bounds error would give none on both sides. -/
def FinishInputs (request : Request i) (c : LinkRoutes.Calls i.types)
    (m : Meanings (LinkRoutes.Program i.types) i.Slots (i.Sections × i.Addresses)) : Prop :=
  ∀ files args p extra kept x t l b, Ready (driven c) m files args p extra kept x t l →
    (driven c).write x t l = some b →
      c.identify x.settings b = DriverFinish.identify (request x.settings l b) b ∧ DriverFinish.Prepared b (request x.settings l b)

/-- Exactly Completes.finish, including success for every ready written image. -/
theorem driver_finish {request : Request i} (input : FinishInputs request c m) :
    ∀ files args p extra kept x t l b, Ready (driven c) m files args p extra kept x t l →
      (driven c).write x t l = some b →
      ∃ out, (driven c).finish x l b = some out ∧ LinkFinish.Extends b out := by
  intro files args p extra kept x t l b ready written
  obtain ⟨call,prepared⟩ := input files args p extra kept x t l b ready written
  obtain ⟨out,run,ext⟩ := DriverFinish.success prepared
  exact ⟨out,call.trans run,ext⟩

#print axioms driver_finish
end LinkReference.Equivalence
