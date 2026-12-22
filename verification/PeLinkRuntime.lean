import PeLinkRuntimeFrames
import PeLinkRuntimeTls
import PeLinkRuntimeConfig
import PeLinkRuntimeResources

/-! Check what Windows reads from a PE image at run time. The answer comes
from the bytes alone, and `checkRuntime_sound` says what an accepted image
means. -/
namespace PeLink
open CoreLink

structure Runtime where
  /-- Rows of the exception directory. -/
  functions : Array Unwind
  tls : Option Tls
  config : Option Config
  resources : Option Resources
  deriving Repr, Inhabited

/-- The tables that the directories of an image name, and no others, have
the meaning that `Frames`, `TlsFacts`, `ConfigFacts` and `ResourceFacts` state. -/
structure RuntimeFacts (m : Memory) (r : Runtime) : Prop where
  frames : Frames m r.functions
  tls : ∀ a n, m.directory 9 = some (a,n) → ∃ t, r.tls = some t ∧ TlsFacts m a t
  noTls : m.directory 9 = none → r.tls = none
  config : ∀ a n, m.directory 10 = some (a,n) → ∃ c, r.config = some c ∧ ConfigFacts m a c
  noConfig : m.directory 10 = none → r.config = none
  resources : ∀ a n, m.directory 2 = some (a,n) → ∃ t, r.resources = some t ∧ ResourceFacts m a n t
  noResources : m.directory 2 = none → r.resources = none

def Memory.checkRuntime (m : Memory) : Result Runtime := do
  return ⟨← m.checkFrames,← m.checkTls,← m.checkConfig,← m.checkResources⟩

theorem Memory.checkRuntime_sound {m : Memory} {r : Runtime} (h : m.checkRuntime = .ok r) : RuntimeFacts m r := by
  obtain ⟨functions,hf,h⟩ := bind_ok.mp h
  obtain ⟨tls,ht,h⟩ := bind_ok.mp h
  obtain ⟨config,hc,h⟩ := bind_ok.mp h
  obtain ⟨resources,hr,h⟩ := bind_ok.mp h
  cases h
  simp only [checkTls] at ht
  simp only [checkConfig] at hc
  simp only [checkResources] at hr
  refine ⟨checkFrames_sound hf,?_,?_,?_,?_,?_,?_⟩
  · intro a n e
    simp only [e] at ht
    obtain ⟨_,_,ht⟩ := bind_ok.mp ht
    obtain ⟨t,ok,ht⟩ := bind_ok.mp ht
    cases ht
    exact ⟨t,rfl,checkTlsAt_sound ok⟩
  · intro e; simp only [e] at ht; cases ht; rfl
  · intro a n e
    simp only [e] at hc
    obtain ⟨c,ok,hc⟩ := bind_ok.mp hc
    obtain ⟨_,_,hc⟩ := bind_ok.mp hc
    cases hc
    exact ⟨c,rfl,checkConfigAt_sound ok⟩
  · intro e; simp only [e] at hc; cases hc; rfl
  · intro a n e
    simp only [e] at hr
    obtain ⟨t,ok,hr⟩ := bind_ok.mp hr
    cases hr
    exact ⟨t,rfl,checkResourcesAt_sound ok⟩
  · intro e; simp only [e] at hr; cases hr; rfl

/-- For any address in an accepted image, the unwinder finds the function
that holds it and its record, or that no listed function holds it. -/
theorem Memory.unwinds {m : Memory} {r : Runtime} (h : m.checkRuntime = .ok r) (pc : Nat) :
    match lookup r.functions pc with
    | some f => f ∈ r.functions ∧ f.start ≤ pc ∧ pc < f.stop ∧
        ∃ frame, m.frame f = .ok frame ∧ Described m r.functions f frame
    | none => ∀ f ∈ r.functions, pc < f.start ∨ f.stop ≤ pc := by
  have ok := (checkRuntime_sound h).frames
  split
  · rename_i f e
    have := (lookup_exact ok.order).mp e
    exact ⟨this.1,this.2.1,this.2.2,ok.described f this.1⟩
  · rename_i e
    intro f mem
    refine Decidable.byContradiction fun no => ?_
    have := (lookup_exact ok.order (pc := pc)).mpr ⟨mem,by omega,by omega⟩
    simp [e] at this

end PeLink
