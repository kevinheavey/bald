import LinkBatchRefines
import Lean

/-! Check the full dependency closure, including both Rust writers. -/
open LinkReference.Batch
run_cmd do
  for thm in [``LinkReference.Binding.row_values, ``decoded, ``noop_read, ``marker_read, ``repair_none,
      ``noop_ok, ``lookupAt_numberOf,
      ``actual, ``resolves, ``collected, ``Symbols.reads, ``Symbols.prepared,
      ``step_ok, ``replay, ``LinkObjects.Rows.ordered, ``all_parts,
      ``link_agrees, ``audit_agrees, ``stripped_agrees] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected dependency {ax} in {thm}"
