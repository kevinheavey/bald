import Lean
import LinkGuardHistory
import LinkGuardStores

namespace LinkGuard

run_cmd do
  for name in [``accepted,``correct,``installed,``error_iff,``Installed.stores,``Installed.retry,
      ``histories,``at_edit,``rollback] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end LinkGuard
