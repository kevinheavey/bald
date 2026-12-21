import KindFlags

/-! Strip-all survives a later debug-only switch. A validated section
policy exposes exactly the requested flags, including compression. -/
open Aeneas Aeneas.Std Result kind kind.policy_input link
namespace Wasm.Kind.Link

def keeps : Strip → Bool
  | .None => true
  | _ => false

def all : Strip → Bool
  | .All => true
  | _ => false

def sections (s : Strip) (z : Bool) : Sections :=
  match s with
  | .None => .Keep
  | .Debug => .StripDebug z
  | .All => .StripAll z

theorem strip_eq (s : Strip) : Strip.Insts.CoreCmpPartialEqStrip.eq s .None = ok (keeps s) := by
  cases s <;> simp [keeps,Strip.Insts.CoreCmpPartialEqStrip.eq,Discriminant.read_discriminant,Strip.read_discriminant]

theorem alsoDebug (s : Strip) :
    kind.debug s = ok (if all s then .All else .Debug) := by
  cases s <;> simp [kind.debug,Strip.strip_debug,strip_eq,keeps,all]

theorem exposed (s : Strip) (zip : Bool) (legal : !(zip && keeps s)) :
    policy_flags (sections s zip) = ok (all s,!(keeps s),zip) := by
  cases s <;> cases zip <;>
    simp_all [policy_flags,sections,keeps,all,Sections.strips_all,Sections.strips_debug,
      core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,Sections.Insts.CoreCmpPartialEqSections.eq,
      Sections.compressed,Discriminant.read_discriminant,Sections.read_discriminant]

#print axioms strip_eq
#print axioms alsoDebug
#print axioms exposed

end Wasm.Kind.Link
