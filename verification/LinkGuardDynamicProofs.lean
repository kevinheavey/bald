import Lean
import LinkGuardDynamicHistory

namespace LinkGuardDynamic

run_cmd do
  for name in [``View.linked,``accepted,``correct,``error_iff,``unrelated,``refused,
      ``recovered,``last,``at_edit,``native,``ordinary,``tls,``fast] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end LinkGuardDynamic
