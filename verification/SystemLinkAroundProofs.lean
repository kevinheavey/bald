import SystemLinkBehindProofs
import SystemLinkChosenProofs

/-! Which libraries a program exports names for. -/
namespace SystemLink
open Std

/-- The libraries that count for the exports of a program: those that the search chose, and those beside them. -/
theorem program_around {o : Options} {inputs : List Input} {x : Image} (ok : prepare o inputs = .ok x) :
    ∃ m files c es, Searched o inputs files ∧ (asking o m).Chooses files c es ∧ ∃ r : Resolved, r.libraries = c.libraries ∧
      ∀ lib, (lib ∈ x.plan.link.source.libraries ∨ lib ∈ x.plan.link.source.outside) ↔ lib ∈ c.libraries ∨ r.Beside o.lazy inputs lib := by
  obtain ⟨fate,index,last,_,stays,one,trimmed,_,_,link,_⟩ := prepare_steps ok
  obtain ⟨m,files,c,es,_,searched,chosen,⟨libs,r,same,out⟩,_⟩ := settleNames_exact one
  refine ⟨m,files,c,es,searched,chosen,r,same,fun lib => ?_⟩
  rw [link,trimmed.outside,libs,out,Resolved.around_iff]

end SystemLink
