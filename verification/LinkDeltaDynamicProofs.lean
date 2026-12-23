import Lean
import LinkDeltaDynamic

namespace LinkDelta.Dynamic

run_cmd do
  for name in [``exact_target,``certified,``no_stores,``edits] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end LinkDelta.Dynamic
