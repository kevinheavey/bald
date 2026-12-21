import Lean
import LinkGuardRuntimeHistory

namespace LinkGuardRuntime

run_cmd do
  for name in [``accepted,``correct,``refusal,``native,``sparse,``last,``rollback,
      ``at_edit,``retry,``fast] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end LinkGuardRuntime
