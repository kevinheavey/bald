import DynScriptInsertProofs
import LinkRelocatableFiles
import LinkIdenticalFiles
import DynScriptBankProofs
import DynScriptBankAliasProofs
import LinkReferenceScriptDiscardProofs
import LinkReferenceScriptOriginProofs
import LinkReferenceScriptSource
import LinkStaticVersionProofs
import LinkStaticProofs
import LinkReferenceNamedLive
import LinkMarkerBinding
import LinkReferenceNamedValues
import LinkCrelProofs
import LinkPicDataProofs
import LinkPicRepair
import LinkPicTableProofs
import LinkPicOperandProofs
import LinkPicScriptAuditProofs
import LinkPicOffsetProofs
import LinkPicRuntimeProofs
import LinkPicRuntimeAuditProofs
import LinkPicBootstrap
import LinkPicSharingProofs
import LinkPicDirectLoadProofs
import LinkArchiveAsks
import LinkSharedAsks
import LinkRefused
import LinkReferenceEmptyProofs
import LinkReferenceIpltProofs
import LinkReferenceHandleProofs
import LinkReferenceLegacyProofs
import LinkReferenceOrderProofs
import LinkReferenceUnwindProofs
import LinkReferenceFrameAuditProofs
import LinkReferenceDwarfProofs
import LinkReferenceTlsProofs
import LinkTlsLowerProofs
import LinkTlsRows
import LinkMovedRows
import LinkPreparedRows
import LinkReferenceTlsAuditProofs
import LinkReferenceScriptFrameProofs
import LinkReferencePadding
import LinkReferenceCoalescing
import LinkReferenceFileBound
import LinkReferenceFillProofs
import LinkReferenceScriptLoads
import LinkReferenceScriptBanks
import LinkReferencePhysicalProofs
import LinkReferenceScriptPriority
import LinkReferenceLoongArchOutput
import LinkReferenceBranchStubProofs
import LinkReferenceGotReachProofs
import LinkReferencePPC64Proofs
import LinkReferencePPC64SetupProofs
import LinkReferencePPC64OmitProofs
import LinkReferencePPC64ShortProofs
import LinkReferenceAArch64AddressProofs
import LinkReferenceScriptSymbolProofs
import LinkReferenceScriptProvideProofs
import LinkReferenceScriptPhdrRuntimeProofs
import LinkReferenceScriptPhdrInputs
import LinkReferenceOverlayProofs
import LinkReferenceScriptNoteProofs
import LinkReferenceScriptPadding
import LinkReferenceScriptVacantProofs
import LinkReferenceScriptRootProofs
import LinkReferenceScriptDataProofs
import LinkReferenceAArch64Conditional
import LinkReferenceAArch64PrefixProofs
import LinkReferenceAArch64DispatchProofs
import LinkReferenceInteriorProofs
import LinkReferenceAArch64PatchProofs
import LinkReferenceAArch64ReturnProofs
import LinkReferenceAArch64GotProofs
import LinkReferenceArchArchiveProofs
import LinkReferenceArchFrameProofs
import LinkReferenceArchFrameExtentProofs
import LinkReferenceArchGotProofs
import LinkReferenceArchOffsetProofs
import LinkReferenceArchScriptProofs
import LinkReferenceRiscVMetadataProofs
import LinkReferenceRiscVControlProofs
import LinkReferenceRiscVRangeProofs
import LinkReferenceRiscVFastProofs
import LinkReferenceRiscVLayoutProofs
import LinkReferenceRiscVOrderProofs
import LinkReferenceArchLiteralProofs
import LinkReferenceRiscVFlowProofs
import LinkReferenceRiscVReturnProofs
import LinkReferenceIntervals
import LinkReferenceSequenceProofs
import LinkReferenceArchives
import LinkReferenceStages
import LinkReferenceEquivalence
import LinkReferenceNoted
import LinkReferenceMoved
import LinkReferenceTargets
import LinkReferenceNameRows
import LinkReferenceGroupRows
import LinkReferenceCommanded
import LinkFinishRead
import LinkReferenceWholeProofs
import LinkReferenceReplay
import LinkReferenceFold
import LinkResolveVisit
import LinkReferenceUpgrade
import LinkReferenceCommon
import LinkReferenceStrippedProofs
import LinkReferenceMarkers
import LinkReferenceCfi
import LinkReferenceAnonymous
import LinkReferenceZero
import LinkReferenceUnique
import LinkReferenceCommands
import LinkReferencePublished
import LinkReferenceVisibility
import LinkReferencePropertyProofs
import LinkReferenceArchPropertyProofs
import LinkReferenceNoteProofs
import LinkReferenceExtended
import LinkReferenceEntityRows
import LinkReferenceEntityCuts
import LinkReferencePartSites
import LinkReferenceExports
import LinkReferenceWinnerRow
import LinkReferenceAbsolute
import Lean
import LinkReferenceBytes
import LinkReferenceRefinement
import LinkReferenceWeak
import LinkReferenceIndex
import LinkReferenceIdentity
import LinkReferenceOutput

/-! Check all dependencies of the exported reference results, including
the agreement proofs for the replacement writer and the real ELF reader. -/
open LinkReference
run_cmd do
  for name in [``Arch.advance_exact, ``Arch.advance_physical, ``Arch.machine_read, ``Arch.word_read,
      ``Arch.Audit.plt_alternatives, ``Arch.weak_plt32_read,
      ``Arch.Audit.check_iff, ``Arch.Audit.accepted, ``Arch.Audit.loaded, ``Arch.Audit.rebuilt,
      ``Arch.Audit.properties, ``Arch.Audit.feature_declared,
      ``Relr.Mapping.empty_load, ``Arch.empty_tail, ``WideBss.owner, ``Mapping.past_bss,
      ``Arch.loaded, ``Arch.pc32_read, ``Arch.relative_read, ``Arch.slot_relative_read, ``Arch.audited,
      ``Arch.finished, ``Arch.acceptable, ``Arch.checked_image, ``Arch.linked,
      ``Arch.Frame.Extent.preserved, ``Arch.Frame.Extent.decode,
      ``Arch.Frame.inventory, ``Arch.Frame.sequential_inventory, ``Arch.Frame.entry_iff, ``Arch.Frame.selected, ``Arch.Frame.extent,
      ``Arch.Frame.contained, ``Arch.Frame.cie_sites, ``Arch.Frame.header_sites,
      ``Arch.Frame.initial_pc, ``Arch.Frame.record_read,
      ``Arch.Frame.reserved, ``Arch.Infer.replayed,
      ``Arch.Infer.removal_bound, ``Arch.Infer.included, ``Arch.Infer.probe_bound,
      ``Arch.Script.resolved, ``Arch.Script.published, ``Arch.Script.generated,
      ``Arch.Script.linked, ``Arch.Script.audited,
      ``Arch.Got.keys, ``Arch.Got.location, ``Arch.Got.read,
      ``Arch.byte_read, ``Arch.half_read, ``Arch.installed, ``Arch.materialized, ``Arch.literal64_read,
      ``RiscV.Extensions.version_order, ``RiscV.Extensions.origin, ``RiscV.Extensions.includes,
      ``RiscV.Attributes.roundTrip, ``RiscV.Attributes.selected, ``RiscV.Attributes.retained,
      ``RiscV.Attributes.written, ``RiscV.Attributes.linked,
      ``RiscV.Attributes.agreement, ``RiscV.Attributes.permitted,
      ``RiscV.anchor_exact, ``RiscV.address_read, ``RiscV.address_image,
      ``RiscV.jal_read, ``RiscV.pair_read, ``RiscV.return_pc,
      ``RiscV.Flow.selected, ``RiscV.Flow.entry, ``RiscV.Flow.closed,
      ``RiscV.Flow.predecessor, ``RiscV.Flow.incoming_edge,
      ``RiscV.Flow.fixed_entry, ``RiscV.Flow.matching, ``RiscV.Flow.restores,
      ``RiscV.arithmetic_operands, ``RiscV.stack_operands, ``RiscV.no_incoming, ``RiscV.incoming_advance,
      ``RiscV.rebased_read, ``RiscV.choice_exact, ``RiscV.relative_read, ``RiscV.relative_image,
      ``RiscV.immediate16_read, ``RiscV.GotRelax.matched, ``RiscV.GotRelax.selected,
      ``RiscV.fixed_edges, ``RiscV.candidate_saving, ``RiscV.GotRelax.fixed_size,
      ``RiscV.GotRelax.rows_bounded, ``RiscV.GotRelax.minimum_size,
      ``RiscV.GotRelax.preserves, ``RiscV.GotRelax.loads_bounded,
      ``Arch.GotReach.kept_after_slots,
      ``Arch.GotReach.resident, ``Arch.GotReach.auipc, ``Arch.GotReach.page, ``Arch.GotReach.pcaddi,
      ``RiscV.GotRelax.retained_mono, ``RiscV.anchoredRows_indexed, ``RiscV.refersTo_indexed,
      ``RiscV.GotRelax.subset, ``RiscV.GotRelax.selects, ``RiscV.GotRelax.global_minimum,
      ``RiscV.GotRelax.retained, ``RiscV.control_read, ``RiscV.control_image,
      ``RiscV.GotRelax.call_image, ``RiscV.Isa.effective,
      ``RiscV.Fast.settled, ``RiscV.packed_bound, ``RiscV.constant_dot, ``RiscV.widthFloor_valid,
      ``RiscV.displacement_interval, ``RiscV.LayoutSearch.minimum,
      ``RiscV.LayoutSearch.layout_minimum,
      ``RiscV.initial_savings, ``RiscV.widening, ``RiscV.progress, ``RiscV.fixed_point,
      ``RelaxSearch.Problem.optimal, ``RiscV.forecast_bound, ``RiscV.widths_bounded,
      ``RiscV.exact_search, ``RiscV.complete, ``RiscV.globally_optimal,
      ``RiscV.Far.aligned, ``RiscV.Far.sequence, ``RiscV.Far.emitted,
      ``RiscV.Expand.full_test, ``RiscV.Expand.inverse_branch, ``RiscV.Expand.inverse_cb,
      ``RiscV.Returns.last_resume, ``RiscV.Returns.feasible_layout,
      ``RiscV.Returns.endpoint, ``RiscV.Returns.layout_same, ``RiscV.Returns.bridge_image,
      ``RiscV.Expand.fixed_range,
      ``RiscV.Expand.continuation, ``RiscV.Expand.implicit_edge,
      ``RiscV.Expand.relay_progress, ``RiscV.Expand.relay_cut,
      ``RiscV.Expand.relay_target, ``RiscV.Expand.island_delta,
      ``RiscV.Fast.guided_plan, ``RiscV.Fast.fits_of_solved,
      ``RiscV.forecast_shift, ``RiscV.Window.between_fits, ``RiscV.Window.possible_of_fits,
      ``RiscV.Window.cap_bound, ``RiscV.Window.limit_bound, ``RiscV.forecast_saves,
      ``RiscV.encoded_windows, ``RiscV.forecast_widths, ``RiscV.width_search,
      ``OutputTables.abi_names, ``OutputTables.abi_length, ``OutputTables.abi_shoff,
      ``OutputTables.abi_st, ``OutputTables.abi_strings, ``OutputTables.abi_slot,
      ``OutputTables.abi_symbol, ``PPC64.branch_read, ``PPC64.prefix_read,
      ``Arch.Infer.PowerOmit.empty_load, ``Arch.Infer.PowerOmit.only_pointer,
      ``Arch.Infer.PowerOmit.relro_anchor, ``Arch.Infer.PowerShort.independent_operands,
      ``Arch.Infer.PowerShort.observed, ``Arch.Infer.PowerShort.signed_address,
      ``Arch.Infer.PowerSetup.observed, ``Arch.Infer.PowerSetup.unchanged,
      ``PPC64.halves_read, ``PPC64.branch_image, ``PPC64.prefix_image, ``PPC64.entry_byte,
      ``Arch.BranchStub.guarded, ``Arch.BranchStub.restore_disjoint, ``Arch.Interior.fixed_delta,
      ``Arch.BranchStub.power_roundtrip, ``Arch.BranchStub.loong_roundtrip, ``LoongArch.bypass_bound,
      ``LoongArch.branch_read, ``LoongArch.call_read, ``LoongArch.pcaddi_read,
      ``LoongArch.page_read, ``LoongArch.forecasts, ``LoongArch.settled,
      ``LoongArch.transfer_read, ``LoongArch.transfer_image,
      ``RiscV.weak_target, ``RiscV.weak_base, ``RiscV.resolved_target,
      ``RiscV.needed_exact, ``RiscV.settled, ``RiscV.call_read, ``RiscV.call_image,
      ``RiscV.branch_read, ``RiscV.cj_read, ``RiscV.cb_read, ``RiscV.store_read,
      ``AArch64.address_read, ``AArch64.address_image, ``AArch64.Relax.address_image,
      ``AArch64.completed, ``AArch64.filled,
      ``AArch64.reused, ``AArch64.covered, ``AArch64.extended, ``AArch64.guard_read,
      ``AArch64.gotLoad_read, ``AArch64.gotLoad_image, ``AArch64.gotRelative_read,
      ``AArch64.Returns.protected_row, ``AArch64.Returns.padding, ``AArch64.Returns.bridge_image,
      ``AArch64.Returns.preserved, ``AArch64.Prefix.restored,
      ``AArch64.branch_site, ``AArch64.guarded_image,
      ``AArch64.Patch.resolved, ``AArch64.Patch.selected, ``AArch64.Patch.word_image,
      ``AArch64.Relax.independent,
      ``AArch64.Prefix.planned, ``AArch64.Prefix.distance,
      ``AArch64.Dispatch.routed, ``AArch64.Dispatch.transfer_read,
      ``Arch.Interior.Gap.distance, ``AArch64.Interior.nearby,
      ``AArch64.Interior.earlier_reach, ``AArch64.Interior.sequential,
      ``AArch64.Prefix.ordered, ``AArch64.Prefix.packed,
      ``AArch64.Prefix.contents, ``AArch64.Prefix.guard_image,
      ``AArch64.conditional_image, ``AArch64.Relax.conditional_image,
      ``AArch64.Relax.branch_image, ``AArch64.Relax.compact_read, ``AArch64.Relax.pair_image,
      ``AArch64.branch_exact, ``AArch64.branch_read, ``AArch64.adrp_read, ``AArch64.low_read,
      ``AArch64.adr_read, ``AArch64.scaled_read, ``AArch64.branch_image,
      ``identification, ``ordinary_permissions, ``link_correct, ``link_complete, ``check_iff, ``roundTrip,
      ``Canonical.checked_file, ``Canonical.padding, ``Canonical.position, ``Canonical.reproducible,
      ``Canonical.generated, ``Canonical.same_domain,
      ``Packing.zero_tail, ``Packing.zero_load, ``Packing.zero_gap,
      ``Startup.padding_iff, ``Startup.protected_padding, ``Merge.startup_byte,
      ``LinkObjects.StartupAudit.complete_words, ``Directory.Protected.apart,
      ``Packing.slot_start, ``Packing.aligned, ``Packing.disjoint, ``Packing.Group.alignment,
      ``LinkPlan.selectBy_eq, ``LinkPlan.selected_shared, ``LinkPlan.keptBy_shared, ``LinkPlan.kept_shared,
      ``NameIndex.compiled,
      ``Packing.Buckets.equivalent, ``Packing.Buckets.compiled,
      ``Relr.Elf.number_direct,
      ``LinkObjects.input_order, ``LinkObjects.priority_plan,
      ``Handle.published,
      ``Iplt.no_resolver, ``Iplt.hidden, ``Iplt.published, ``Iplt.empty_range,
      ``EmptyArrays.supplied, ``EmptyArrays.equal, ``EmptyArrays.hidden, ``EmptyArrays.published, ``EmptyArrays.audited,
      ``Arrays.selected, ``Arrays.source, ``Arrays.ordered, ``Arrays.typed, ``Arrays.header, ``Arrays.dense, ``Arrays.callback,
      ``Arrays.callback_at, ``Arrays.legacy_format, ``Arrays.legacy_entries, ``Arrays.legacy_callback,
      ``LinkOrder.source, ``LinkOrder.owner, ``LinkOrder.ordered, ``LinkOrder.followed, ``LinkOrder.header,
      ``Packing.coalesced, ``Packing.maximal, ``Packing.ascending,
      ``Packing.runs_bound, ``Packing.program_bound,
      ``Packing.load_order, ``Packing.load_boundary, ``Packing.zero_program_bound,
      ``Packing.wide_program_bound, ``Packing.file_bound, ``Packing.file_end_bound,
      ``Packing.ordinary_perm, ``Packing.grouped, ``Packing.limits, ``Packing.Region.spans,
      ``Packing.Region.Separated.trans, ``Packing.Region.step,
      ``Packing.congruent, ``Packing.separate, ``Packing.Region.outputs_ordered,
      ``member_section, ``member_parts, ``region_section,
      ``output_groups, ``slot_section, ``layout_exact, ``separated, ``slot_span, ``file_exact,
      ``ScriptData.capture, ``ScriptData.encoded, ``ScriptData.materialized, ``ScriptData.loaded_word,
      ``ScriptData.loaded_reservation, ``Packing.ScriptLayout.reservation,
      ``ScriptRoots.override, ``ScriptRoots.requests, ``ScriptRoots.retained,
      ``ScriptRoots.winner, ``ScriptRoots.kept,
      ``Relr.Dynamic.Script.Glob.accept_iff, ``Relr.Dynamic.Script.FileFilter.test_iff,
      ``Relr.Dynamic.Script.BankExpr.partition, ``Relr.Dynamic.Script.BankExpr.computed,
      ``Relr.Dynamic.Script.BankExpr.declared, ``Relr.Dynamic.Script.BankExpr.initialized,
      ``Relr.Dynamic.Script.Banks.added, ``Relr.Dynamic.Script.Banks.parsed,
      ``Relr.Dynamic.Script.Banks.idempotent, ``Relr.Dynamic.Script.Banks.shared,
      ``Relr.Dynamic.Script.orphan_slot, ``Relr.Dynamic.Script.Insert.locked,
      ``Relr.Dynamic.Script.Insert.moved, ``Relr.Dynamic.Script.Insert.conserved,
      ``Relr.Dynamic.Script.Index.compiled, ``Relr.Dynamic.Script.Index.roots_eq,
      ``Packing.ScriptLayout.Pool.take_eq,
      ``ScriptPhdr.member_alignment, ``ScriptPhdr.allocated_congruent,
      ``ScriptPhdr.residue, ``ScriptPhdr.adjusted_congruent, ``ScriptPhdr.inventoryDeclared,
      ``ScriptPhdr.allocated_after, ``ScriptPhdr.after_headers,
      ``ScriptPhdr.labels_at, ``ScriptPhdr.segments_count, ``ScriptPhdr.declared_count, ``ScriptPhdr.live_segment,
      ``ScriptPhdr.header_room, ``ScriptPhdr.only_headers, ``ScriptPhdr.vacant_after,
      ``ScriptPhdr.recovered, ``ScriptPhdr.audited, ``ScriptPhdr.note_address, ``ScriptPhdr.audited_physical,
      ``ScriptPhdr.vacant_readback, ``ScriptPhdr.separate_empty,
      ``ScriptPhdr.grouped, ``ScriptPhdr.output_order,
      ``ScriptPhdr.placed_exact, ``ScriptPhdr.within_output, ``ScriptPhdr.Within.houses,
      ``Runtime.Image.unwritten, ``ScriptPhdr.outside_fields, ``ScriptPhdr.encoded,
      ``ScriptPhdr.instruction_span, ``ScriptPhdr.outside_instructions,
      ``ScriptPhdr.padding_byte, ``ScriptPhdr.zero_load_gap, ``ScriptPhdr.allocated_before,
      ``ScriptPhdr.payload_bounds, ``ScriptPhdr.zero_prefix, ``ScriptPhdr.zero_gap,
      ``ScriptPhdr.input_section, ``ScriptPhdr.packed_input,
      ``Houses.stored, ``input_stored, ``packed_storage,
      ``ScriptPhdr.Metadata.unbacked, ``ScriptPhdr.Metadata.prepared, ``ScriptPhdr.Metadata.readback,
      ``ScriptPhdr.Metadata.link_checked, ``ScriptPhdr.Metadata.published,
      ``ScriptPhdr.Metadata.audited, ``ScriptPhdr.covered_iff, ``ScriptPhdr.count, ``ScriptPhdr.named_load, ``ScriptPhdr.readback,
      ``ScriptPhdr.prepared, ``ScriptPhdr.link_checked, ``ScriptPhdr.implements,
      ``ScriptPhdr.physical_address, ``ScriptPhdr.published, ``ScriptPhdr.loaded_output,
      ``Overlay.arranged, ``Overlay.member_location, ``Overlay.shared_byte, ``Overlay.linked, ``Overlay.audited,
      ``ScriptPhdr.Property.preserves, ``ScriptPhdr.property_payload, ``ScriptPhdr.published_note, ``ScriptPhdr.property_views,
      ``ScriptProvide.active_iff, ``ScriptProvide.surveyed, ``ScriptProvide.settled,
      ``ScriptSymbols.declared, ``ScriptSymbols.object_value,
      ``ScriptSymbols.resolved, ``ScriptSymbols.evaluated, ``ScriptSymbols.published, ``ScriptSymbols.relocated,
      ``Packing.ScriptLayout.contained, ``Packing.ScriptLayout.memory_outputs,
      ``Relr.Dynamic.Region.chosen, ``Relr.Dynamic.Script.spent,
      ``Relr.Dynamic.Script.least_power, ``Relr.Dynamic.Script.requested,
      ``Relr.Dynamic.Script.sub_requested, ``LinkObjects.Part.realign_input, ``LinkObjects.Part.realign_empty,
      ``LinkObjects.parse_adjusted,
      ``Packing.Group.minimum, ``Relr.Dynamic.Script.compound, ``Relr.Dynamic.Script.shadow,
      ``Relr.Dynamic.Script.top_assert, ``Packing.ScriptLayout.empty_body,
      ``Packing.ScriptLayout.priority_order,
      ``Packing.ScriptLayout.strict_execution, ``Packing.ScriptLayout.defined_in_order,
      ``Packing.ScriptLayout.late_values, ``Packing.ScriptLayout.field_extent,
      ``Packing.ScriptLayout.strict_top, ``Packing.ScriptLayout.strict_body,
      ``Packing.ScriptLayout.selected, ``Packing.ScriptLayout.planned, ``Packing.ScriptLayout.scripted,
      ``Packing.ScriptLayout.replayed, ``Packing.ScriptLayout.positions, ``Packing.ScriptLayout.named_iff,
      ``Packing.ScriptLayout.solved, ``Packing.ScriptLayout.read_header_size,
      ``Packing.ScriptLayout.audited_placement,
      ``Packing.ScriptLayout.winner, ``Packing.ScriptLayout.placed_symbol,
      ``Packing.ScriptLayout.scheduled_fills, ``ScriptFill.encoded, ``ScriptFill.loaded,
      ``Packing.ScriptLayout.scheduled, ``Packing.ScriptLayout.keep_roots, ``Packing.ScriptLayout.keep_root,
      ``LinkPlan.ScriptKeep.member, ``LinkPlan.ScriptKeep.target, ``Packing.ScriptLayout.keep_discarded,
      ``packed_section, ``script_placement, ``programTable, ``LinkReference.entry, ``image_load, ``refinement,
      ``link_directory, ``checked_directory, ``readback, ``global_boundary, ``read_header,
      ``pool_read, ``output_symbol, ``OutputTables.read_sections, ``read_symbols,
      ``OutputTables.section_count, ``OutputTables.directory_fields, ``OutputTables.read_index_table,
      ``OutputTables.index_word, ``OutputTables.resolve_output, ``OutputTables.indexed_row,
      ``LinkObjects.Ar.index_iff, ``LinkObjects.Ar.raw_map, ``LinkObjects.Ar.providers,
      ``Bsd.header_span, ``Bsd.raw_map, ``Bsd.sorted_map, ``Bsd.providers, ``Bsd.first_provider,
      ``Bsd.directory_index, ``Bsd.chain, ``Bsd.indexed, ``Bsd.occurrence,
      ``Thin.raw_map, ``Thin.providers, ``Thin.external_file, ``Thin.occurrence,
      ``archive_slot, ``physical_member, ``LinkObjects.Ar.indexed, ``LinkObjects.Ar.Chain.member,
      ``LinkBuckets.exact_rows, ``LinkObjects.readParts_indexed, ``containedSites_iff,
      ``LinkPlan.oracle_exact, ``LinkReference.observed_indexed,
      ``LinkPlan.AddressIndex.atBase_build, ``LinkPlan.AddressIndex.plan_fields,
      ``LinkPlan.AddressIndex.covered_checked, ``layout_indexed,
      ``withBases_eq, ``registered_iff, ``all_placements, ``Pic.usesGot_indexed,
      ``LinkObjects.SectionAudit.matching_rows, ``LinkObjects.LocalAudit.unique,
      ``LinkObjects.EmptyLocal.unique, ``LinkObjects.EmptyLocal.mapped,
      ``Sharing.relocated_apart, ``LinkObjects.RecordAt.nonliteral,
      ``Initialized.literal, ``Entities.relocated_whole, ``initialized_of_load,
      ``LinkResolve.valid_indexed, ``LinkResolve.winners_exact, ``LinkUnique.first_eq,
      ``uniqueGlobals_exact, ``LinkPlan.selectBy_eq,
      ``Mapping.readonly_zero,
      ``LinkProperty.ordered, ``LinkProperty.stack_limit, ``LinkProperty.requested,
      ``LinkProperty.keep_nonzero,
      ``LinkFirst.exact, ``LinkFirst.owners_exact,
      ``LinkResolve.competing_indexed, ``LinkResolve.losers_indexed,
      ``LinkObjects.Job.forLabels_exact,
      ``LinkResolve.choose_indexed, ``LinkResolve.select_indexed, ``LinkArchiveQueue.exact,
      ``LinkObjects.groupName_source, ``LinkObjects.groupName_small,
      ``LinkObjects.Declarations.group_rows, ``LinkObjects.Declarations.ordinary_rows,
      ``LinkObjects.indexed_declarations, ``LinkObjects.input_facts, ``LinkObjects.loaded_units, ``LinkObjects.indexed_selection,
      ``LinkResolve.LinkOnce.physical, ``LinkResolve.LinkOnce.members,
      ``LinkResolve.LinkOnce.claims, ``LinkResolve.LinkOnce.first_legacy,
      ``LinkObjects.Sources.group, ``discarded_group, ``constant_live,
      ``SectionOf.unique, ``labels_unique, ``global_unique,
      ``request_iff, ``local_visibility_byte, ``visibility_byte,
      ``LinkProperty.machines_apart, ``LinkProperty.numbers_distinct,
      ``LinkProperty.feature, ``LinkProperty.needed, ``LinkProperty.used, ``LinkProperty.listed,
      ``LinkNote.records, ``LinkNote.within, ``Notes.source, ``Notes.selected, ``Notes.published,
      ``PropertyAudit.selected, ``PropertyAudit.written, ``PropertyAudit.merge_bytes, ``PropertyAudit.observed,
      ``read_programs, ``Boundaries.resolvedWith, ``Boundaries.winnerWith,
      ``Merge.separate_layout, ``Merge.matching_host, ``Merge.programs_read, ``Merge.verified,
      ``Merge.write_correct, ``Merge.checked_image,
      ``Merge.boundary, ``Merge.symbol_row, ``Merge.boundary_row,
      ``Entities.alias_input, ``Entities.label_row, ``Entities.local_row, ``Entities.boundary_row,
      ``Entities.expanded, ``Entities.same_files, ``Entities.winner, ``Entities.selected, ``Entities.moved, ``Entities.read,
      ``Entities.literal_byte, ``Entities.original, ``Entities.target_entry, ``Entities.relocated,
      ``Entities.unchanged, ``Entities.packed_cases, ``Entities.unmarked_layout, ``Entities.resolved,
      ``LinkObjects.parse_shape, ``Entities.divides_cuts, ``Entities.entry_unique, ``Entities.entry_sites, ``Entities.entry_eligible,
      ``Entities.link_correct, ``Entities.check_iff, ``Entities.checked_image, ``Entities.unmarked_apart, ``Entities.audited,
      ``SectionBounds.Absent.roundtrip, ``SectionBounds.Absent.decoded,
      ``SectionBounds.Absent.missing, ``SectionBounds.Absent.undefined,
      ``SectionBounds.weak_zero, ``SectionBounds.weak_relocated,
      ``WeakDynamic.eligible, ``WeakDynamic.undefined, ``SectionBounds.dynamic_zero,
      ``SectionBounds.provided, ``SectionBounds.unused, ``SectionBounds.winner,
      ``SectionBounds.extent, ``SectionBounds.constructed, ``SectionBounds.rooted,
      ``SectionBounds.run_ok, ``SectionBounds.audited, ``SectionBounds.visibility,
      ``SectionBounds.published_row, ``SectionBounds.relocated,
      ``Merge.alias_base, ``Merge.alias_row,
      ``Boundaries.resolved, ``Boundaries.winner, ``Boundaries.published, ``Boundaries.relocated,
      ``Boundaries.linked, ``Boundaries.checked_image, ``Boundaries.accepted, ``Boundaries.audited,
      ``placed_apart, ``Intervals.separated, ``apart_exact, ``LinkLayout.checkFields_iff, ``LinkLayout.sorted_decision,
      ``Sharing.placed_sharing, ``Sharing.containsFields_iff,
      ``Sharing.verify_iff, ``Sharing.overlap, ``Sharing.same_bytes, ``Sharing.physical_field, ``Sharing.loaded,
      ``Sharing.merged_bytes, ``Sharing.normalized, ``Sharing.agrees, ``Sharing.audited,
      ``row_binding, ``lookup_image, ``assignment_wins, ``published_label, ``published_global, ``external_origin, ``winner_label, ``winner_row, ``part_unique,
      ``Winning.found, ``symbol_address, ``local_address, ``local_origin, ``local_winner, ``section_target, ``retains_target,
      ``Stripped.audit_iff, ``Stripped.agrees, ``Stripped.addresses, ``Stripped.recovered_base,
      ``Stripped.complete, ``Stripped.link_complete, ``Stripped.path, ``Stripped.necessary, ``Stripped.audit_link_iff,
      ``LinkObjects.byName_exact, ``LinkObjects.Hints.propagate_indexed, ``Pic.Audit.discover_indexed,
      ``recovered, ``LinkReference.Hints.Accurate.walk, ``LinkReference.Hints.located,
      ``fieldByte, ``Replays.empty, ``Replays.cons, ``Replays.store, ``Replays.complete,
      ``Selector.append, ``Selector.pending_iff, ``Selector.allocation, ``Selector.storage,
      ``Selector.effective, ``Selector.representable, ``Selector.inputs, ``Selector.fits,
      ``Selector.free_iff, ``Selector.uninstalled, ``Selector.append_installed,
      ``LinkResolve.choose_eq, ``LinkResolve.Trace.settled, ``LinkResolve.Trace.reason,
      ``LinkResolve.demand_iff, ``extraction_mode, ``upgrade_closed,
      ``LinkResolve.allocation_iff, ``LinkResolve.maxima, ``LinkResolve.normalize_ordinary,
      ``LinkResolve.large_iff,
      ``LinkObjects.Sources.request, ``common_origin, ``common_selected, ``common_resolution,
      ``common_unique, ``common_wins, ``common_part, ``common_requirement, ``common_storage,
      ``Mapping.extent, ``Placement.load, ``Placement.aligned,
      ``Pic.Fixed.resolved, ``Pic.Fixed.missing_dynamic, ``Pic.prepared_source, ``Pic.prepared_pie,
      ``Pic.link_correct, ``Pic.link_fields, ``Pic.write_correct, ``Pic.check_iff, ``Pic.key_iff, ``Pic.slot_iff,
      ``Pic.Combined.link_correct, ``Pic.Combined.equivalent, ``Pic.Combined.header_views, ``Pic.Combined.fields_included,
      ``Pic.Combined.tpoff_field, ``Pic.Combined.local_exec, ``Pic.Combined.tls_fixed, ``Pic.Combined.bootstrap,
      ``Pic.Combined.machine, ``Pic.Combined.linked, ``Pic.Combined.lookup_frames,
      ``Pic.Aligned.bias, ``Pic.Aligned.rebased, ``Pic.pie_aligned, ``Pic.link_placement,
      ``Pic.inspected_inputs, ``Pic.property_written, ``Pic.link_property, ``Pic.link_notes, ``Pic.link_tables,
      ``Pic.Repair.pending_exact, ``Pic.Repair.equivalent, ``Pic.Repair.installed,
      ``Pic.Repair.no_stores, ``Pic.Repair.edits,
      ``Pic.Bootstrap.addresses, ``Pic.Bootstrap.walk_load, ``Pic.Bootstrap.window,
      ``Pic.Bootstrap.schedule, ``Pic.Bootstrap.result, ``Pic.Bootstrap.linked,
      ``Pic.Output.verified_once, ``Pic.X86.Steps.preserved, ``Pic.X86.relr_steps, ``Pic.X86.rela_steps,
      ``Pic.X86.rebased, ``Pic.X86.tableWord_at, ``Pic.X86.read_only, ``Pic.X86.execute, ``Pic.X86.linked,
      ``Pic.link_data, ``Pic.Audit.pie_data, ``Pic.data_agrees, ``Pic.body_member,
      ``Pic.agrees, ``Pic.observed_offset,
      ``Pic.keeps_iff, ``Pic.eliminated, ``Pic.operand_offset, ``Pic.operand_agrees,
      ``Pic.Audit.pie_loaded, ``Pic.Audit.pie_slot, ``Pic.loaded_pointer,
      ``Pic.Audit.pie_script, ``Pic.Audit.pie_tables, ``Pic.Audit.resident, ``Pic.Audit.scripted_checked,
      ``Pic.Audit.External.loaded, ``Pic.Audit.External.declared, ``Pic.Audit.External.slot_declared,
      ``Pic.Audit.External.slot_field, ``Pic.Audit.External.spare_apart, ``Pic.Audit.External.pie_reads,
      ``TlsLower.sub_result, ``TlsLower.sub_length,
      ``Pic.Audit.bootstrap_placed, ``Pic.Audit.runtime_checked, ``Pic.Audit.runtime_placed,
      ``Pic.link_dynamic,
      ``Pic.Audit.offset_read, ``Pic.Audit.pie_offset,
      ``Pic.DirectLoad.decoded, ``Pic.DirectLoad.permitted_target,
      ``Pic.Audit.SharingCheck.audited, ``Pic.Audit.SharingCheck.present,
      ``Pic.Audit.audited, ``Pic.Audit.resident_slot, ``Pic.Audit.follows,
      ``Pic.from_base, ``Pic.slot_offset, ``Pic.manifest_slot, ``Pic.rebased, ``Pic.link_rebased,
      ``Pic.shared_slot, ``Pic.shared_after_load,
      ``Pic.direct, ``Pic.link_loaded, ``Pic.biased_destination, ``Pic.relative_correct,
      ``Frames.retained, ``Frames.indexed, ``Frames.relative_exact, ``Frames.lookup,
      ``Frames.Cfa.initial_program, ``Frames.Cfa.exception_program, ``Frames.Cfa.initialized,
      ``Frames.Cfa.selected, ``Frames.Cfa.return_slot,
      ``Frames.Cfa.Dwarf.stepEffect, ``Frames.Cfa.Dwarf.evaluation, ``Frames.Cfa.Dwarf.bounded,
      ``Frames.Cfa.frame_expression, ``Frames.Cfa.address_expression, ``Frames.Cfa.value_expression,
      ``Frames.Audit.scripted, ``Frames.Audit.code, ``Frames.Audit.coverage, ``Frames.Audit.program,
      ``Frames.Stream.Correct.hit, ``Frames.Stream.Correct.rule,
      ``Frames.Audit.agreement, ``Frames.Audit.rules, ``Frames.Audit.rule_at, ``Frames.Audit.caller,
      ``Runtime.ScriptFrames.selected, ``Runtime.ScriptFrames.literal, ``Runtime.ScriptFrames.rendered,
      ``Runtime.Scripted.frame_header, ``Runtime.Scripted.search,
      ``Runtime.Scripted.positions, ``Runtime.Scripted.actual_size, ``Runtime.Scripted.headers,
      ``Runtime.Scripted.resident, ``Runtime.Scripted.template_bytes,
      ``Runtime.link_correct, ``Runtime.Image.correct, ``Runtime.Image.roundTrip, ``Tls.packed, ``Tls.ordered,
      ``Tls.header_alignment, ``Tls.template_bytes, ``Tls.local_exec,
      ``Tls.Audit.alignment, ``Tls.Audit.envelope, ``Tls.Audit.template_byte, ``Tls.Audit.source_byte,
      ``Tls.Audit.local_exec, ``Tls.Audit.delivered,
      ``Frame.chain, ``Frame.Chain.member, ``Frame.entry, ``Frame.points_to,
      ``Frame.kept_with_code, ``Frame.preserved, ``Frame.end_marker,
      ``LinkStringUnits.allZero_iff, ``LinkStringUnits.number_zero_iff, ``LinkStringUnits.terminated_iff,
      ``string_bytes, ``orderly,
      ``attributes, ``excluded_absent, ``retained_input, ``startup_kept, ``merge_bytes,
      ``anonymous, ``zero_slot, ``zero_origin, ``zero_bytes, ``zero_store,
      ``live_binding, ``site_origin, ``LinkPlan.Correct.missing, ``missing_weak,
      ``absolute_target, ``absolute_bytes, ``absolute_directory, ``LinkObjects.parse_constants,
      ``LinkObjects.Sources.unique, ``LinkObjects.Sources.disjoint, ``absent_parts,
      ``LinkObjects.parsed_plan, ``command_root, ``command_row, ``entry_origin,
      ``LinkObjects.completeSites_indexed,
      ``LinkObjects.orderedBindings_iff, ``LinkObjects.firstNonlocal_input,
      ``input_declarations, ``winner_origin, ``size_origin, ``LinkObjects.Declarations.definition,
      ``LinkObjects.Declarations.reference, ``LinkObjects.Sources.candidate, ``LinkObjects.Sources.demand,
      ``LinkObjects.Tables.symbol_bytes, ``LinkObjects.SymbolIndex.encoding, ``LinkObjects.SymbolIndex.escape_iff,
      ``LinkObjects.Tables.index, ``LinkObjects.SymbolIndex.field, ``LinkObjects.IndexField.direct, ``LinkObjects.IndexField.absolute,
      ``LinkObjects.IndexField.common, ``LinkObjects.IndexField.zero,
      ``LinkIndex.split, ``LinkIndex.unique, ``LinkObjects.SymbolIndex.extended, ``LinkObjects.SymbolIndex.reserved,
      ``input_tables, ``LinkObjects.same_name, ``LinkObjects.tables,
      ``LinkObjects.string_iff, ``LinkObjects.StringBytes.small, ``LinkObjects.external_key, ``LinkObjects.local_key,
      ``StaticVersion.view_slots, ``StaticVersion.alias_source, ``StaticVersion.canonical_source,
      ``StaticVersion.row_spelling, ``StaticVersion.rewrite_checked,
      ``StaticVersion.bindings_source, ``StaticVersion.bindings_agree,
      ``LinkCrel.decode_checked, ``StaticRelocations.implicit_signed, ``StaticRelocations.expand_checked,
      ``LinkObjects.bytes_of_key, ``LinkObjects.key_unique, ``LinkObjects.local_unique, ``LinkObjects.separate_names,
      ``Follows.disjoint, ``Follows.translation, ``Follows.shared_page, ``Follows.header_padding,
      ``positioned, ``mapped, ``loaded, ``zero_loaded, ``link_loaded, ``size_bytes, ``same_size_bytes,
      ``prepared, ``LinkObjects.classify_exact, ``LinkObjects.exact_rows, ``LinkObjects.Rows.record,
      ``LinkObjects.Rows.ordered, ``LinkObjects.Records.count, ``link_payload, ``audit_payload,
      ``retains_marker, ``marker_iff, ``marker_kept, ``LinkPlan.kept_sibling, ``LinkPlan.kept_ordered, ``LinkPlan.path_iff,
      ``Operand.writer, ``selected_member, ``relocation,
      ``Sequence.Processes.preserves, ``Sequence.correct, ``Sequence.complete,
      ``ScriptSource.block_exact, ``ScriptSource.startup_first, ``ScriptSource.target_agreement,
      ``Relr.Dynamic.Script.excluded_iff, ``Relr.Dynamic.Script.orphan_iff,
      ``Relr.Dynamic.Script.discarded_dead, ``LinkObjects.first_rule, ``LinkObjects.exclusions,
      ``LinkObjects.removed, ``LinkObjects.live_allowed, ``LinkObjects.orphan_error,
      ``Relr.Dynamic.Script.Load.source, ``Relr.Dynamic.Script.Load.named,
      ``Relr.Dynamic.Script.Load.charged, ``Relr.Dynamic.Script.Load.separation,
      ``Packing.Region.translation, ``Packing.stored, ``Packing.encoded_physical,
      ``Mapping.physical, ``Tls.Audit.physical,
      ``Packing.ScriptOrphans.remaining, ``Packing.ScriptOrphans.common,
      ``LinkScriptCommon.largest, ``LinkScriptCommon.from_file,
      ``Sequence.Mixed.search_trace, ``Sequence.Mixed.finish_exact, ``Sequence.Mixed.finish_fits, ``Sequence.stage_passes, ``Sequence.command_links, ``Sequence.mixed_exact,
      ``ScriptOrigins.pick_exact, ``Sequence.once, ``selected_member_slot, ``inspected_inputs, ``Sequence.advance_exact, ``Sequence.advance_success, ``Sequence.occurrence, ``Sequence.lower_exact,
      ``Whole.physical, ``Whole.expand_iff, ``Whole.interval, ``Whole.prepared_slot,
      ``Equivalence.reference_equivalent, ``Equivalence.noted, ``Equivalence.native, ``Equivalence.Asks.note, ``LinkArchive.linked, ``LinkArchive.asks, ``LinkShared.Run.linked, ``LinkShared.Run.asks, ``LinkRefused.broken, ``Edited.moved_sound, ``Edited.prepared_moved, ``Named.Placed.loads,
       ``Edited.prepared_reads, ``Named.Resolves.reasons, ``Named.Resolves.hints, ``Named.Resolves.revalue,
      ``Equivalence.audited, ``Equivalence.audited_runtime, ``Targets.ordinary, ``Targets.runtime, ``Targets.note_sites, ``Targets.note_unnamed,
      ``linked, ``executable_entry, ``verifyAt_iff, ``auditImage_iff, ``audited_link,
      ``audit_agrees, ``revision_agrees, ``LinkReference.compare, ``LinkPlan.Correct.targets, ``LinkObjects.archive_exact,
      ``LinkFinish.finish_loaded, ``LinkFinish.Stage.run_extends, ``LinkFinish.Readable.read, ``LinkFinish.identified, ``LinkFinish.Extends.stamped, ``LinkFinish.note_list, ``LinkFinish.debugSections_hold, ``LinkZlib.deflate_sound,
      ``LinkEdit.encode_sound, ``LinkRelocatable.link_complete, ``LinkIdentical.fold_equivalent,
      ``LinkIdentical.Equivalent.behavior] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"
