import CliHistory
import CliArchiveRefines
import CliFinishRefines
import CliMultipleRefines
import CliSlots
import CliStartupRefines
import CliSwitchRefines
import CliModeRefines
import CliVisibleModes
import CliDispatchRefines
import CliJoinedRoute
import CliThreadHistory
import CliValidateThread
import CliFlavorRefines
import CliRoleRun
import CliGuardPath
import CliLimitHistory
import CliLimitRoute
import CliClusterQueue
import CliGuardSearch
import CliShippedRun
import CliControlShipped
import CliWarningRun
import CliAnswerPlan
import CliSeparatorRoute
import CliPrefixRun
import CliInfoRefines
import CliInputsRefines
import CliPolicyRefines
import CliSlotGrammar
import CliWriterRefines

/-! Inspect the transitive dependencies of the public contracts. This
includes the Rust translations, the library models and the specifications. -/
open Lean in
run_cmd do
  let targets : List Name := [``CliGroups.partition, ``CliGroups.owned, ``CliGroups.stop, ``CliGroups.truncated,
      ``CliArchive.first, ``CliArchive.numbering, ``CliArchive.Extracted.earliest,
      ``CliArchive.Extracted.increment, ``CliArchive.Extracted.decrement, ``CliArchive.Extracted.allocate,
      ``CliArchive.Extracted.override, ``CliArchive.Extracted.lazyOperand, ``CliArchive.Extracted.stamp,
      ``CliArchive.Extracted.transition, ``CliArchive.Extracted.fromStart, ``CliArchive.Extracted.report,
      ``CliFinish.Extracted.finish, ``CliFinish.Extracted.capture,
      ``CliFinish.Extracted.afterPrefix, ``CliFinish.Extracted.prepare,
      ``CliMultiple.gnu, ``CliMultiple.sticky, ``CliMultiple.Extracted.decision,
      ``CliDriver.darwin_only_ld, ``CliDriver.owned, ``CliDriver.stop, ``CliDriver.first_elf,
      ``CliDriver.last_gnu, ``CliDriver.overrides,
      ``CliDriver.Extracted.base, ``CliDriver.Extracted.llvm_syntax, ``CliDriver.Extracted.selection,
      ``CliDriver.Extracted.start, ``CliDriver.Extracted.exhausted, ``CliDriver.Extracted.stop,
      ``CliDriver.Extracted.bounds, ``CliDriver.Extracted.owned, ``CliDriver.Extracted.partition,
      ``CliGroups.same_heads, ``CliGroups.change_values, ``CliGroups.after_stop,
      ``CliVisibleModes.projection, ``CliVisibleModes.dispatch, ``CliVisibleModes.visible, ``CliVisibleModes.decision, ``CliVisibleModes.same,
      ``CliVisibleModes.values, ``CliVisibleModes.stopped, ``CliMode.Extracted.select_history,
      ``CliWords.Extracted.new, ``CliWords.Extracted.buffered, ``CliWords.Extracted.next,
      ``CliWords.Extracted.contents, ``CliWords.Extracted.exhausted, ``CliWords.Extracted.claimed,
      ``CliWords.Extracted.declined, ``CliWords.Extracted.restore,
      ``CliHead.Extracted.retry, ``CliHead.Extracted.short, ``CliHead.Extracted.fresh,
      ``CliHead.Extracted.order, ``CliHead.Extracted.argv,
      ``CliOperand.decision, ``CliOperand.separate, ``CliOperand.missing,
      ``CliRoute.switch, ``CliRoute.semantics, ``CliRoute.fallback, ``CliRoute.stream, ``CliRoute.arguments,
      ``CliRoute.output, ``CliRoute.preserve, ``CliRoute.independent,
      ``CliGroups.inside, ``CliGroups.resume, ``CliDriver.Extracted.seek, ``CliDriver.Extracted.seek_again,
      ``CliDriver.Parser.decisions, ``CliDriver.Extracted.spelling, ``CliDriver.Extracted.candidate,
      ``CliDriver.Extracted.normalized, ``CliDriver.Extracted.together,
      ``CliChoice.stop, ``CliChoice.cons, ``CliChoice.keep, ``CliChoice.veto,
      ``CliChoice.Extracted.winner, ``CliChoice.Extracted.argv,
      ``CliChoice.Extracted.groups, ``CliChoice.Extracted.selected,
      ``CliChoice.missing, ``CliChoice.separate, ``CliChoice.no_joined, ``CliChoice.skip_cpu,
      ``CliChoice.offered, ``CliChoice.source, ``CliDriver.Extracted.check, ``CliDriver.Extracted.gate,
      ``CliChoice.Extracted.single_option, ``CliChoice.Extracted.long_option, ``CliChoice.Extracted.one_dash,
      ``CliChoice.Extracted.first_equals, ``CliChoice.Extracted.exclusions,
      ``CliChoice.Extracted.cpu, ``CliChoice.Extracted.joined, ``CliChoice.Extracted.from_group,
      ``CliChoice.Extracted.one_group, ``CliChoice.Extracted.select, ``CliChoice.Extracted.input,
      ``CliChoice.Extracted.eligible, ``CliChoice.Extracted.safe,
      ``CliChoice.Extracted.traversal, ``CliChoice.Extracted.resolve,
      ``CliDriver.Extracted.emulation, ``CliDriver.Extracted.agree,
      ``CliInfo.history, ``CliInfo.hidden, ``CliInfo.stop, ``CliInfo.gnu_first, ``CliInfo.elf_help,
      ``CliInfo.continues, ``CliInfo.Extracted.recognized, ``CliInfo.Extracted.declined,
      ``CliInfo.Extracted.history, ``CliInfo.Extracted.heads, ``CliInfo.Extracted.short,
      ``CliQuote.cons, ``CliQuote.silent, ``CliQuote.quiet, ``CliQuote.step, ``CliQuote.through,
      ``CliQuote.suffix, ``CliQuote.explicit_wins, ``CliQuote.exclusive,
      ``CliQuote.Extracted.parse, ``CliQuote.Extracted.covered, ``CliQuote.Extracted.separate_width,
      ``CliQuote.Extracted.update, ``CliQuote.Extracted.history, ``CliQuote.Extracted.mode,
      ``CliQuote.Extracted.detect, ``CliQuote.Extracted.startup, ``CliQuote.Extracted.bounded,
      ``CliIndex.certified, ``CliIndex.stored, ``CliIndex.injective, ``CliIndex.Valid.locate,
      ``CliShipped.Index.checked, ``CliShipped.Index.exactName, ``CliShipped.Index.lookup,
      ``CliShipped.validateWord, ``CliShipped.countOperands,
      ``CliControl.truncate, ``CliControl.first, ``CliControl.cursor, ``CliControl.filtered,
      ``CliControl.endpoint, ``CliControl.trimmed, ``CliControl.beginScan,
      ``CliControl.full, ``CliShipped.controls,
      ``CliControl.Filtered.yields, ``CliControl.Filtered.fold,
      ``CliControl.Filtered.foldLast, ``CliControl.Filtered.last,
      ``CliWarnings.eqDriver, ``CliWarnings.readFatal, ``CliWarnings.readQuiet, ``CliWarnings.readWanted,
      ``CliWarnings.applyOne, ``CliWarnings.scanAll, ``CliWarnings.accumulated, ``CliWarnings.run,
      ``CliAnswer.same, ``CliAnswer.scanVisible, ``CliAnswer.firstHelp, ``CliAnswer.recover,
      ``CliAnswer.candidate, ``CliAnswer.checkLimit, ``CliAnswer.lastLimit,
      ``CliAnswer.plan, ``CliAnswer.rejected, ``CliAnswer.spelling,
      ``CliTrie.valid, ``CliTrie.lower, ``CliTrie.step, ``CliTrie.complete, ``CliTrie.longest,
      ``CliTrie.compute, ``CliTrie.recognize, ``CliTrie.exactWins, ``CliTrie.anyBit, ``CliTrie.prepend,
      ``CliSorted.read, ``CliSorted.increasing, ``CliSorted.compareName,
      ``CliSorted.find, ``CliSorted.lookup_iff, ``CliSorted.nativeTable, ``CliSorted.peTable,
      ``CliSorted.nativeBit, ``CliSorted.peBit, ``CliWidths.key, ``CliWidths.peLookup,
      ``CliWidths.knownPe, ``CliWidths.nativeOperand,
      ``CliWidths.peDeclared, ``CliWidths.peRead, ``CliWidths.peClone,
      ``CliWidths.expanded, ``CliWidths.preferPE, ``CliWidths.peOperands,
      ``CliWidths.Catalogue.find, ``CliWidths.Catalogue.dashed, ``CliWidths.Catalogue.flags,
      ``CliWidths.matchSchema, ``CliWidths.exactEntry, ``CliWidths.nativeEntry,
      ``CliCount.wide_eq, ``CliCount.narrow_eq, ``CliCount.bounded, ``CliCount.base, ``CliCount.unsigned,
      ``CliThreads.choose, ``CliThreads.accepted, ``CliThreads.interval, ``CliThreads.jobs, ``CliThreads.parse_eq,
      ``CliThreads.apply_eq, ``CliThreads.accepted_eq, ``CliThreads.observe, ``CliThreads.effective,
      ``CliThreads.single, ``CliThreads.bare, ``CliThreads.peek, ``CliThreads.other, ``CliThreads.owned,
      ``CliThreads.attached_eq, ``CliThreads.attachedSlot, ``CliThreads.unchanged, ``CliThreads.normalized,
      ``CliThreads.afterRoute, ``CliThreads.llvm, ``CliThreads.gnu, ``CliThreads.last, ``CliThreads.disable,
      ``CliThreads.joinedRoute, ``CliThreads.suffix, ``CliThreads.selectedCount, ``CliThreads.fromWord,
      ``CliThreads.destinationOf, ``CliThreads.one, ``CliThreads.validate, ``CliThreads.history, ``CliThreads.finish,
      ``CliLeading.canonical, ``CliLeading.allowed, ``CliLeading.driver, ``CliLeading.select,
      ``CliLeading.consumes, ``CliLeading.isolated,
      ``CliText.stripByte, ``CliText.containsByte, ``CliSlot.delimiter, ``CliPath.absolute,
      ``CliPath.assistance, ``CliPath.raw, ``CliPath.classify, ``CliPath.inspect_eq,
      ``CliLimit.decimalSigned, ``CliLimit.count, ``CliLimit.signedRange, ``CliLimit.accepted,
      ``CliLimit.endpoints, ``CliLimit.parse, ``CliLimit.parts, ``CliLimit.partition,
      ``CliLimit.update, ``CliLimit.gate, ``CliLimit.history, ``CliLimit.last, ``CliLimit.fromWord,
      ``CliGuard.prefixSearch, ``CliGuard.clusters, ``CliGuard.peLong,
      ``CliGuard.selected, ``CliGuard.secondPass,
      ``CliCluster.spelling, ``CliCluster.commands, ``CliCluster.grouped, ``CliCluster.scanned,
      ``CliCluster.prefixOf, ``CliCluster.parse_eq, ``CliCluster.success, ``CliCluster.boundary,
      ``CliCluster.decision, ``CliCluster.enqueued, ``CliCluster.scheduled, ``CliCluster.fromWord,
      ``CliGuard.relink, ``CliGuard.report, ``CliGuard.misread, ``CliGuard.validated_eq,
      ``CliGuard.early, ``CliGuard.gate, ``CliGuard.accepted, ``CliGuard.route,
      ``CliWidths.Check.rewriteQuestion, ``CliGuard.normalized_eq, ``CliGuard.fromWord,
      ``CliPath.dispatch, ``CliPath.workers,
      ``CliTail.literal, ``CliTail.untouched, ``CliTail.partition, ``CliTail.separator,
      ``CliTail.asOperand, ``CliTail.atHead, ``CliTail.handoff, ``CliTail.fromCursor,
      ``CliSlot.eqFold, ``CliSlot.introducer, ``CliWidths.Check.link,
      ``CliWidths.Check.eqDriver, ``CliWidths.Check.neDriver, ``CliWidths.Check.lastChance,
      ``CliWidths.Check.extensions, ``CliWidths.Check.takeSuffix, ``CliWidths.Check.selectLibrary,
      ``CliWidths.Check.scriptOverride, ``CliWidths.Check.bits, ``CliWidths.Check.vocabularies,
      ``CliWidths.Check.initial, ``CliWidths.Check.allSwitches, ``CliWidths.Check.checkGnu,
      ``CliWidths.Check.classify, ``CliWidths.Check.selected, ``CliWidths.Check.prepare,
      ``CliWidths.Check.joinedKey, ``CliWidths.Check.accepted, ``CliWidths.Check.workers, ``CliThreads.checked,
      ``CliNumeric.threads, ``CliNumeric.small, ``CliWidths.native, ``CliWidths.pe,
      ``CliWidths.unwrap, ``CliWidths.gnu, ``CliWidths.order, ``CliWidths.amount,
      ``CliWidths.early, ``CliText.hasEquals, ``CliWidths.look, ``CliWidths.dispatch,
      ``CliWidths.realizes, ``CliStartup.realizes, ``CliStartup.separate, ``CliVisibleModes.production,
      ``CliDarwin.atCut, ``CliDarwin.visible, ``CliDarwin.silent, ``CliDarwin.spelling,
      ``CliDarwin.walk, ``CliDarwin.classify, ``CliStartup.detected, ``CliStartup.detected_iff,
      ``CliWasm.takes, ``CliWasm.spelling, ``CliWasm.sameStep, ``CliWasm.seek, ``CliWasm.reach,
      ``CliWasm.possible, ``CliWasm.visible, ``CliWasm.absent, ``CliWasm.walk, ``CliWasm.classify,
      ``CliWasm.explicit, ``CliWasm.bfd, ``CliWasm.noMarker, ``CliStartup.wasmOptions, ``CliStartup.wasm_iff,
      ``CliStartup.invocation, ``CliStartup.responseOwns, ``CliStartup.override,
      ``CliStartup.represents, ``CliStartup.separator, ``CliStartup.edges, ``CliStartup.decide,
      ``CliNumeric.identical, ``CliNumeric.ascii_edges, ``CliNumeric.splitDigits, ``CliNumeric.lookahead,
      ``CliCommon.Extracted.classify, ``CliCommon.Extracted.count, ``CliCommon.Extracted.owned,
      ``CliSwitch.Extracted.classify, ``CliSwitch.Extracted.unrecognized,
      ``CliMode.from_requests, ``CliMode.Extracted.from_requests, ``CliMode.Extracted.shared,
      ``CliArgs.ownership, ``CliArgs.aliases, ``CliArgs.decode, ``CliArgs.unique, ``CliArgs.project,
      ``CliArgs.restore, ``CliArgs.effective_order, ``CliArgs.partial_search, ``CliArgs.recorded,
      ``CliArgs.capture, ``CliArgs.decisions, ``CliArgs.same_driver, ``CliArgs.policy_history,
      ``CliArgs.Extracted.underflow, ``CliArgs.Extracted.scope, ``CliArgs.Extracted.input,
      ``CliPolicy.history, ``CliPolicy.independent, ``CliPolicy.commute, ``CliPolicy.Extracted.history,
      ``CliPolicy.Extracted.defaults, ``CliPolicy.Extracted.output, ``CliPolicy.Extracted.diagnostics,
      ``CliSpelling.treatment, ``CliSpelling.separated, ``CliSpelling.single, ``CliSpelling.arity,
      ``CliSpelling.strip, ``CliSpelling.eligible, ``CliSpelling.parts_eq, ``CliSpelling.normal,
      ``CliSpelling.undefined, ``CliSpelling.fromOriginal, ``CliSpelling.next_value,
      ``CliPrefix.Single.classify, ``CliPrefix.Single.rightLength, ``CliPrefix.Single.recognized,
      ``CliAbbrev.foreign, ``CliAbbrev.visible, ``CliAbbrev.guard, ``CliAbbrev.ownership,
      ``CliAbbrev.single, ``CliAbbrev.extra, ``CliAbbrev.ambiguous, ``CliAbbrev.unique,
      ``CliAbbrev.resolve, ``CliAbbrev.catalogue, ``CliAbbrev.row, ``CliAbbrev.words,
      ``CliAbbrev.search, ``CliAbbrev.expansion,
      ``CliGnu.Names.classify, ``CliGnu.Names.rightLength, ``CliGnu.Names.recognized,
      ``CliGnu.Required.classify, ``CliGnu.Required.rightLength, ``CliGnu.Required.recognized,
      ``CliGnu.recognize, ``CliGnu.member, ``CliGnu.letter, ``CliGnu.cluster, ``CliGnu.operands,
      ``CliLong.classify, ``CliLong.rightLength, ``CliLong.recognized,
      ``CliCanonical.attached_single, ``CliCanonical.force_double, ``CliCanonical.to_single,
      ``CliCanonical.classify, ``CliCanonical.aliasLookup, ``CliNormalize.contains, ``CliNormalize.takesValue,
      ``CliNormalize.guarded, ``CliNormalize.choose, ``CliNormalize.canonical, ``CliNormalize.fresh,
      ``CliNormalize.splitInput, ``CliNormalize.decision, ``CliNormalize.shortJoined,
      ``CliRoute.partitioned, ``CliRoute.attached, ``CliRoute.parserAttached,
      ``CliText.same, ``CliText.starts, ``CliText.startsChar, ``CliText.trim, ``CliText.split,
      ``CliSlot.elf_table, ``CliSlot.translated_table, ``CliSlot.coff_table, ``CliSlot.classify,
      ``CliSlot.defaultGrammar, ``CliSlot.selected, ``CliSlot.destinationOf, ``CliSlot.assigned, ``CliSlot.fromWords,
      ``CliDeferred.Extracted.slot_eq, ``CliDeferred.Extracted.mixed, ``CliDeferred.Extracted.diagnostics,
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
