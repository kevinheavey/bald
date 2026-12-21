import Lean
import LinkHistoryOperands
import LinkHistorySections

open LinkHistoryNative

run_cmd do
  for name in [``Publication.repair, ``Publication.stores, ``Publication.operands,
      ``every_edit, ``Sections.every_publication] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"
