import VersionDecisions
import LinkReferenceDynamicVersionScript

/-! The same independent flags as version_rules122.rs. Use the reference's
real matcher on n, with globals before locals as in VersionScript.ofTokens. -/
namespace VersionDecisions
open LinkReference.Dynamic
open Relr.Dynamic (Version)

def script (lld eg el g l sg sl later : Bool) : VersionScript :=
  let rules : List (Bool × VersionRule) := [
    (eg,⟨[86],false,.literal [110]⟩),
    (g,⟨[86],false,.glob [.literal 'n',.star]⟩),
    (sg,⟨[86],false,.glob [.star]⟩),
    (el,⟨[86],true,.literal [110]⟩),
    (l,⟨[86],true,.glob [.star,.literal 'n']⟩),
    (sl,⟨[86],true,.glob [.star]⟩),
    (later,⟨[87],true,.glob [.star,.literal 'n',.star]⟩)]
  { active := true, lld, nodes := [⟨[86],[],false⟩,⟨[87],[],false⟩],
    rules := (rules.filter Prod.fst).map Prod.snd }

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- The version in the name survives both localization and a default alias.
W's pattern is irrelevant to V. For W the exact local in V matters only to LLD's default. -/
theorem named_matrix : ∀ lld eg el g l sg sl later d : Bool,
    let s := script lld eg el g l sg sl later
    let v : Version := ⟨[86],!d,none⟩
    let w : Version := ⟨[87],!d,none⟩
    s.assign [110] (some v) none = (!exports lld d el eg el g l sg sl,some v) ∧
    s.assign [110] (some w) none = (!exports lld d el false false false later false false,some w) := by
  decide +kernel

/-- The later local is strictly later than the matching global, if present.
Compare both visibility and the version of a public plain name. -/
theorem plain_matrix : ∀ lld eg el g l sg sl later : Bool,
    let s := script lld eg el g l sg sl later
    let winner := if eg then some false else if el then some true else none
    let c := classifyWith lld false winner false g (l || later) later sg sl false
    let result := s.assign [110] none none
    result.1 = decide (c = .hide) ∧
    (result.1 = false → result.2 = if c = .fallback then none else some ⟨[86],false,none⟩) := by
  decide +kernel

/-- An exact local in a different node outranks a base glob for a plain
name and an LLD default definition, but never for n@V. -/
def cross (lld : Bool) : VersionScript :=
  let s := script lld false false true false false false false
  {s with rules := s.rules ++ [⟨[87],true,.literal [110]⟩]}

theorem cross_node : ∀ lld : Bool,
    let s := cross lld
    (s.select [110] none).any (·.hidden) = true ∧
    (s.select [110] (some ⟨[86],true,none⟩)).any (·.hidden) = false ∧
    (s.select [110] (some ⟨[86],false,none⟩)).any (·.hidden) = lld := by
  decide +kernel

end VersionDecisions
