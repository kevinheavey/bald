import LinkTargetApplied
import LinkTargetZero
import LinkTargetScan
import LinkTargetBounds
import LinkTargetExports
import LinkTargetImports
import LinkTargetIndexed
import LinkTargetPhysical
import Lean

/-! Audit both the successful paths and the fallbacks. -/
open LinkReference.Binding
run_cmd do
  for theoremName in [``header, ``absolute, ``common, ``ifunc, ``missing, ``in_section, ``dropped, ``placed,
      ``pinned, ``retained, ``preemptible, ``imported_fallback, ``escaped, ``retained_ifunc,
      ``data_bound, ``within_iff, ``not_reserved, ``not_bound, ``fallback, ``weak_zero, ``reserved_missing, ``resolve, ``selected_value,
      ``write_both, ``declined, ``link_agrees, ``audit_agrees,
      ``symbol_read, ``string_read, ``read_row, ``SameSymbol.header,
      ``Reads.unique, ``eligible_row, ``image_winner, ``globals_exact, ``absent_image, ``indexed_bytes,
      ``Reads.rowAt_ok, ``Hit.unique, ``probe_exact, ``collect_exact, ``lookup_file_exact, ``unchanged, ``scan_bytes,
      ``rela_layout, ``pod_copy, ``unpack, ``read_rela, ``rela_resolve, ``read_record,
      ``decode_code, ``patch_slot, ``base_fits, ``patch_bytes,
      ``zero_fallback, ``zero_fresh, ``local_bytes, ``from_image, ``global_bytes, ``missing_bytes, ``absolute_symbol] do
    for ax in ← Lean.collectAxioms theoremName do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected dependency {ax} in {theoremName}"
