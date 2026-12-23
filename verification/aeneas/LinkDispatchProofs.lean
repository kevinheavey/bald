import LinkDispatchInput
import Lean

/-! Audit the generated entry points and the proofs of success and rejection. -/
open LinkReference.Dispatch

run_cmd do
  for thm in [``bald_output_apply_merge.symbol_value,
      ``Values.read, ``Values.ordinary, ``Values.merged, ``Values.absent, ``Values.fetch_eq,
      ``bald_output_apply_x86_64_section.scalar.write, ``bald_output_apply_x86_64_section.scalar.handles,
      ``handles, ``scalarChecked, ``scalar_agrees,
      ``Direct.apply, ``Direct.basic.apply, ``Direct.basic.size,
      ``Direct.bald_output_apply_types.RelocationLayout.impl.size_in_place,
      ``Direct.bald_reloc.symbol_size, ``Direct.bald_reloc.size_in_place, ``Sizes.selected,
      ``Direct.bald_output_apply_routing.plt_address, ``noPlt, ``rangeError, ``size,
      ``noSymbolic, ``noUnapplied, ``dispatch, ``gate, ``basic,
      ``LinkReference.Dispatch.apply, ``writer, ``atSite_writes, ``applied, ``Environment.singleton] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected dependency {ax} in {thm}"
