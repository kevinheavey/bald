import CliHistory
import CliSlots
import CliReaderRefines
import CliPrefixRefines
import CliCommonRefines
import CliSwitchRefines
import CliModeRefines
import CliInputsRefines
import CliPolicyRefines
import CliDeferredRefines
import CliWriterRefines

/-! Inspect the transitive dependencies of the public contracts. This
includes the Rust translations, the library models and the specifications. -/
open Lean in
run_cmd do
  let targets : List Name := [``CliGroups.partition, ``CliGroups.owned, ``CliGroups.stop, ``CliGroups.truncated,
      ``CliDriver.darwin_only_ld, ``CliDriver.owned, ``CliDriver.stop, ``CliDriver.first_elf,
      ``CliDriver.last_gnu, ``CliDriver.overrides,
      ``CliDriver.Extracted.base, ``CliDriver.Extracted.llvm_syntax, ``CliDriver.Extracted.selection,
      ``CliDriver.Extracted.start, ``CliDriver.Extracted.exhausted, ``CliDriver.Extracted.stop,
      ``CliDriver.Extracted.bounds, ``CliDriver.Extracted.owned, ``CliDriver.Extracted.partition,
      ``CliGroups.inside, ``CliGroups.resume, ``CliDriver.Extracted.seek, ``CliDriver.Extracted.seek_again,
      ``CliDriver.Parser.decisions, ``CliDriver.Extracted.spelling, ``CliDriver.Extracted.candidate,
      ``CliDriver.Extracted.normalized, ``CliDriver.Extracted.together,
      ``CliChoice.stop, ``CliChoice.cons, ``CliChoice.keep, ``CliChoice.veto,
      ``CliChoice.Extracted.winner, ``CliChoice.Extracted.argv, ``CliChoice.Extracted.groups, ``CliChoice.Extracted.selected,
      ``CliDriver.Extracted.emulation, ``CliDriver.Extracted.agree,
      ``CliNumeric.ascii_edges, ``CliNumeric.splitDigits, ``CliNumeric.lookahead,
      ``CliCommon.Extracted.classify, ``CliCommon.Extracted.count, ``CliCommon.Extracted.owned,
      ``CliSwitch.Extracted.classify, ``CliSwitch.Extracted.unrecognized,
      ``CliMode.from_requests, ``CliMode.Extracted.from_requests, ``CliMode.Extracted.shared,
      ``CliArgs.ownership, ``CliArgs.aliases, ``CliArgs.decode, ``CliArgs.unique, ``CliArgs.project,
      ``CliArgs.restore, ``CliArgs.effective_order, ``CliArgs.partial_search, ``CliArgs.recorded,
      ``CliArgs.capture, ``CliArgs.decisions, ``CliArgs.same_driver, ``CliArgs.policy_history,
      ``CliArgs.Extracted.underflow, ``CliArgs.Extracted.scope, ``CliArgs.Extracted.input,
      ``CliPolicy.history, ``CliPolicy.independent, ``CliPolicy.commute, ``CliPolicy.Extracted.history,
      ``CliPolicy.Extracted.defaults, ``CliPolicy.Extracted.output, ``CliPolicy.Extracted.diagnostics,
      ``CliDeferred.history, ``CliDeferred.first_error, ``CliDeferred.Extracted.first,
      ``CliDeferred.Extracted.declined, ``CliDeferred.Extracted.claimed, ``CliDeferred.Extracted.invalid,
      ``CliDeferred.Extracted.immediate, ``CliDeferred.Extracted.unregistered, ``CliDeferred.Extracted.add_map,
      ``CliDeferred.Extracted.no_map, ``CliDeferred.Extracted.no_pdb,
      ``CliResponse.roundtrip, ``CliResponse.Extracted.whitespace, ``CliResponse.Extracted.table,
      ``CliResponse.Extracted.posix, ``CliResponse.Extracted.quoted_step, ``CliResponse.Extracted.windows_eof,
      ``CliResponse.Extracted.windows_other, ``CliResponse.Extracted.posix_body,
      ``CliResponse.Extracted.windows_body, ``CliResponse.Extracted.recover]
  for target in targets do
    for ax in ← collectAxioms target do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected dependency {ax} in {target}"
