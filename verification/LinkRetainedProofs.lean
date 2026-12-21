import Lean
import LinkRetainedNative

namespace LinkRetained

run_cmd do
  for name in [``capacity,``frame_size,``empty_size,``retains,``permutation,``unpad,``possible_iff,``written,
      ``reserved,``correct,``Installed.plan,``Installed.null,``histories,``rollback,
      ``anchored,``stable,``inspect,``Installed.compared,``Installed.calls] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end LinkRetained
