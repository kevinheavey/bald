import LinkComdatWriters
import LinkSlotSingle
import LinkKeyRows
import LinkOccCheck
import LinkOccStore
import LinkScatterOffsets
import LinkKeyAccept
import LinkKeyGathered
import LinkKeyRange
import LinkKeyBases
import LinkKeyMapped
import LinkKeyRegions
import LinkBatchShards
import LinkBatchFields
import LinkBatchLld
import LinkBatchKindWriters
import LinkBatchDisabled
import LinkBatchFileIds
import LinkBatchEncounter
import LinkBatchGuarded
import LinkBatchAbsolute
import LinkBatchPacked
import LinkBatchPublished
import LinkReadyState
import LinkReadyFinish
import LinkGlobalUndefined
import LinkReadyOriginal
import LinkReadyImage
import LinkReadyOrder
import LinkReadyTable
import LinkDefiningWinner
import LinkDefiningReplay
import LinkDefiningSize
import LinkDefiningImage
import LinkDefiningLocal
import LinkDefiningOutputs
import LinkSlotStatic
import LinkEagerGlobals
import LinkEagerInput
import LinkEagerImage
import LinkEagerSelect
import LinkEagerPhysical
import LinkEagerBound
import LinkEagerPlaced
import LinkStorageBlock
import Lean

/-! Check the full dependency closure, including both Rust writers. -/
open LinkReference.Batch LinkReference.GlobalValue
run_cmd do
  for thm in [``LinkReference.Binding.row_values, ``decoded, ``anonymous_section, ``FileNames.anonymous,
      ``noop_read, ``marker_read, ``repair_none,
      ``noop_ok, ``lookupAt_numberOf,
      ``Contribution.place, ``LinkReference.Native.place_checked, ``LinkReference.Native.advance_ok,
      ``LinkReference.Native.alignStart_ok, ``LinkReference.Native.separate_ok,
      ``LinkReference.Native.section_ok, ``LinkReference.Native.emit_region,
      ``LinkReference.Native.advanceLoad_ok, ``LinkReference.Native.sectionsFor_ok, ``LinkReference.Native.built,
      ``LinkReference.Native.valid, ``LinkReference.Native.selected, ``LinkReference.Native.lookup,
      ``LinkReference.Native.width, ``LinkReference.Native.encoding, ``LinkReference.Native.encode_ok,
      ``_root_.Locals.ordinary_address, ``LinkReference.LocalValue.liveAddress,
      ``LinkReference.LocalValue.missingOutput, ``LinkReference.LocalValue.specialAddress,
      ``LinkReference.LocalValue.absoluteAddress,
      ``LinkReference.Binding.SectionField.physical, ``LinkReference.Binding.SectionField.transfer,
      ``LinkReference.LocalValue.sectionAt, ``LinkReference.LocalValue.assignedAt,
      ``LinkReference.LocalValue.loaded, ``LinkReference.LocalValue.placed, ``LinkReference.LocalValue.found,
      ``KeyNumbers.bald_resolve_types.shard_of_hash, ``LinkReference.Keys.routed,
      ``LinkReference.Keys.candidate_ok, ``LinkReference.Keys.hit_for,
      ``KeyNumbers.shard_offsets, ``LinkReference.Scatter.offsets,
      ``LinkReference.Scatter.separated, ``LinkReference.Scatter.position,
      ``LinkReference.Scatter.bump_count, ``LinkReference.Scatter.tallied,
      ``LinkReference.Scatter.Stored.unwritten, ``LinkReference.Scatter.Stored.put,
      ``LinkReference.Scatter.Stored.read, ``LinkReference.Scatter.Stored.full,
      ``LinkReference.Scatter.Positioned.advance, ``LinkReference.Scatter.scatter,
      ``LinkReference.Scatter.Sorted.range, ``LinkReference.Scatter.by_file,
      ``suffix_fits, ``sort_files, ``SortedFiles.labels, ``SortedFiles.encounter, ``GatheredImage.ordered,
      ``LinkReference.Scatter.tested, ``LinkReference.Scatter.noted, ``LinkReference.Scatter.masked,
      ``LinkReference.Scatter.MaskOf.skip, ``labels_from_rows, ``extras_of_bucket,
      ``make_mask, ``file_extras, ``Masked.file, ``SortedFiles.masked, ``GatheredImage.masked,
      ``OccData.Occ.impl.original, ``OccData.Occ.impl.wrapped, ``OccData.Occ.impl.set_local, ``OccData.Occ.impl.local,
      ``OccData.original_lengths_fit, ``LinkReference.Occurrence.checked, ``LinkReference.Occurrence.accepted,
      ``LinkReference.Occurrence.make, ``LinkReference.Occurrence.clear, ``LinkReference.Occurrence.tagged,
      ``LinkReference.Occurrence.original, ``LinkReference.Occurrence.reserved, ``LinkReference.Occurrence.side_table,
      ``LinkReference.Occurrence.parts, ``LinkReference.Occurrence.number, ``LinkReference.Occurrence.Stores.unique,
      ``LinkReference.Occurrence.store_original, ``LinkReference.Occurrence.store_side,
      ``terminated_names, ``lengths_iff, ``header_read, ``checked_iff, ``absolute_slot,
      ``encoded_length, ``make_row, ``unpack_row, ``stamp_row, ``record_row, ``record_rows,
      ``recorded_bucket, ``recorded_read, ``pack_file, ``Packed.file, ``packed_files, ``PackedFiles.read,
      ``PackedFiles.divide, ``PackedFiles.ranges, ``GatheredImage.packed, ``GatheredImage.packed_overflow,
      ``save_key, ``PhysicalSlot.index, ``carried_slot, ``assigned_local, ``GatheredImage.packed_workers,
      ``WorkersRead.entry, ``PackedFiles.bucket, ``PackedFiles.row, ``WorkersRead.returned, ``Recorded.publish,
      ``Directory.publication, ``Directory.published_row, ``Directory.published_writer,
      ``GatheredImage.published, ``link_published,
      ``KeyNumbers.bald_resolve_shard_state.InitializedGlobals.impl.new,
      ``KeyNumbers.bald_resolve_shard_state.InitializedGlobals.impl.position,
      ``KeyNumbers.bald_resolve_shard_state.InitializedGlobals.impl.missing,
      ``KeyNumbers.bald_resolve_shard_state.InitializedGlobals.impl.mark,
      ``KeyNumbers.bald_resolve_shard_state.InitializedGlobals.impl.count,
      ``LinkReference.Ready.create, ``LinkReference.Ready.position, ``LinkReference.Ready.inside,
      ``LinkReference.Ready.test, ``LinkReference.Ready.set, ``LinkReference.Ready.clear,
      ``LinkReference.Ready.missing, ``LinkReference.Ready.mark, ``LinkReference.Ready.start,
      ``LinkReference.Ready.Tracks.query, ``LinkReference.Ready.Tracks.first, ``LinkReference.Ready.Tracks.full,
      ``LinkReference.Ready.region, ``LinkReference.Ready.Occupied.reuse, ``LinkReference.Ready.Occupied.write,
      ``LinkReference.Ready.finish_mem, ``LinkReference.Ready.Occupied.step, ``LinkReference.Ready.Occupied.walk,
      ``LinkReference.Ready.Occupied.expose, ``LinkReference.Ready.coverage, ``LinkReference.Ready.build,
      ``Globals.bald_resolve_types.Global.impl.undefined, ``Globals.bald_resolve_types.Global.impl.name,
      ``undefined_global, ``long_name, ``initialized_name, ``winner_name,
      ``borrowed, ``symbol_name, ``original_name, ``initial_name,
      ``LinkReference.Keys.item_at, ``Directory.local_row, ``Directory.id_iff,
      ``Directory.visit, ``Publications.visits, ``ShardVisits.covers, ``ShardVisits.same, ``ShardVisits.first,
      ``ShardVisits.build, ``ShardVisits.name_at, ``Publications.initialized, ``GatheredImage.initialized, ``link_initialized,
      ``Initialized.parts, ``joined_length, ``joined_at, ``NameParts.read,
      ``NameParts.row, ``NameParts.inverse, ``NameParts.order, ``NameParts.exact_names,
      ``name_query, ``initial_fields, ``by_name, ``LinkReference.Batch.stable,
      ``StableTarget.physical, ``StableTarget.lld, ``NameParts.targets, ``NameParts.destination, ``NameParts.supplies,
      ``GatheredImage.targets, ``physical_targets, ``lld_targets, ``link_targets,
      ``SourceId.InputSymbolId.impl.from_usize_unchecked, ``LinkReference.Defining.load_files,
      ``LinkReference.Defining.selected_file, ``LinkReference.Defining.winner_file, ``LinkReference.Defining.source_id,
      ``LinkReference.Defining.rejected, ``LinkReference.Defining.widen, ``LinkReference.Defining.identify,
      ``LinkReference.Defining.loaded, ``LinkReference.Defining.located,
      ``LinkReference.Defining.size_entry, ``LinkReference.Defining.Loaded.winner,
      ``LinkReference.Interleaved.plain_update, ``LinkReference.Defining.ordinary, ``LinkReference.Defining.returned,
      ``LinkReference.Defining.Returned.physical, ``LinkReference.Defining.Returned.missing,
      ``LinkReference.Defining.strict, ``LinkReference.Defining.raw_strict,
      ``LinkReference.Defining.replayed, ``LinkReference.Defining.Returned.common,
      ``LinkReference.Defining.nonempty_slot, ``LinkReference.Defining.physical_symbol,
      ``LinkReference.Defining.Selected.view, ``LinkReference.Defining.chosen,
      ``LinkReference.Defining.View.size, ``LinkReference.Defining.Chosen.size,
      ``LinkReference.Defining.map_slots, ``LinkReference.Defining.fits_host, ``LinkReference.Defining.resolved,
      ``LinkReference.Defining.vector_fits, ``LinkReference.Defining.indexed, ``LinkReference.Defining.active_file,
      ``LinkReference.Defining.Loaded.useSlot, ``LinkReference.Defining.Resolved.use, ``LinkReference.Defining.reader,
      ``TargetImage.sizes, ``physical_sizes, ``lld_sizes, ``link_sizes,
      ``LinkReference.Defining.at_section, ``LinkReference.Defining.plain_flags,
      ``LinkReference.Defining.active_part, ``LinkReference.Defining.Loaded.atSection,
      ``LinkReference.Defining.size_code, ``LinkReference.Defining.required_size,
      ``LinkReference.Defining.own_entry, ``LinkReference.Defining.local_entry,
      ``LinkReference.Defining.global_action, ``LinkReference.Defining.Reader.global_entry,
      ``LinkReference.Defining.split_input, ``LinkReference.Defining.Reader.tables,
      ``LinkReference.Defining.Reader.provides, ``LinkReference.Defining.Reader.writes,
      ``SizeImage.shared, ``physical_sections, ``lld_sections, ``link_sections, ``audit_sections, ``stripped_sections,
      ``LinkReference.Binding.projected, ``LinkReference.Binding.read_projected,
      ``LinkReference.Binding.SectionField.width, ``LinkReference.Binding.SectionField.cast,
      ``LinkReference.Binding.SectionField.bound, ``LinkReference.Binding.SectionField.escape,
      ``LinkReference.Slots.section_read, ``LinkReference.Slots.weak_placement,
      ``LinkReference.Slots.Inspect.winner, ``LinkReference.Slots.Inspect.weak,
      ``LinkReference.Slots.StaticDefinition.resolved, ``LinkReference.Slots.StaticDefinition.flags,
      ``LinkReference.Slots.Static.direct, ``LinkReference.Slots.static_slot,
      ``LinkReference.Defining.FileEntry.size, ``LinkReference.Defining.global_fields,
      ``LinkReference.Defining.global_symbol, ``LinkReference.Eager.Files.definition,
      ``LinkReference.Eager.length, ``LinkReference.Eager.boundary, ``LinkReference.Eager.Files.use,
      ``LinkReference.Eager.transfer_ok, ``LinkReference.Eager.winner, ``LinkReference.Eager.copied,
      ``LinkReference.Eager.mapped,
      ``LinkReference.Eager.tables, ``LinkReference.Eager.agrees, ``LinkReference.Eager.Tables.live,
      ``LinkReference.Eager.Tables.source, ``LinkReference.Eager.Tables.slot, ``LinkReference.Eager.Tables.rows,
      ``LinkReference.Eager.Tables.complete, ``LinkReference.Eager.Complete.entry,
      ``LinkReference.Eager.Complete.fetched,
      ``normalized_values, ``LinkReference.Eager.Complete.supplies, ``LinkReference.Eager.Tables.writes,
      ``SharedImage.eager, ``physical_eager, ``lld_eager, ``link_eager, ``audit_eager, ``stripped_eager,
      ``LinkReference.Eager.located_id, ``LinkReference.Eager.from_id, ``LinkReference.Eager.delivered,
      ``LinkReference.Eager.selects, ``LinkReference.Eager.stable,
      ``addressed, ``scanned_for, ``LinkReference.Eager.correct, ``LinkReference.Eager.compatible,
      ``selected_eager, ``link_selected, ``audit_selected, ``stripped_selected,
      ``LinkReference.Eager.from_global, ``LinkReference.Eager.by_globals,
      ``LinkReference.Eager.mismatch, ``LinkReference.Eager.reuse, ``EagerImage.bound, ``link_bound,
      ``LinkReference.Eager.cell_kept, ``LinkReference.Eager.cell_dropped, ``LinkReference.Eager.cell_flag,
      ``LinkReference.Defining.section_count, ``LinkReference.Eager.Tables.directory,
      ``LinkReference.Eager.Directory.checked, ``LinkReference.Eager.Directory.weak,
      ``LinkReference.Eager.Directory.winner, ``BoundImage.placed, ``link_placed,
      ``LinkReference.Keys.shard_count, ``LinkReference.Keys.local_check,
      ``LinkReference.Keys.prepared_counts, ``LinkReference.Keys.guard_counts,
      ``NameData.Faithful.permutation, ``GatheredImage.shard_size, ``GatheredImage.worker_checks,
      ``FitsShards.of_total, ``GatheredImage.local_fits, ``GatheredImage.guarded, ``GatheredImage.overflow,
      ``KeyNumbers.occurrence_key, ``LinkReference.Keys.saved_value, ``LinkReference.Keys.choice,
      ``LinkReference.Keys.retained, ``LinkReference.Keys.reprobe, ``LinkReference.Keys.same_cell,
      ``LinkReference.Keys.cell_key, ``LinkReference.Keys.chosen,
      ``LinkReference.Keys.visited, ``LinkReference.Keys.recorded, ``LinkReference.Keys.gathered,
      ``LinkReference.Keys.legal, ``LinkReference.Keys.Marks.effect, ``LinkReference.Keys.Marks.complete,
      ``LinkReference.Keys.marked, ``LinkReference.Keys.frozen,
      ``KeyBitmap.key_words, ``KeyBitmap.number_range, ``LinkReference.Keys.grouped,
      ``LinkReference.Keys.binary_at, ``LinkReference.Keys.present_at, ``LinkReference.Keys.borrowed,
      ``LinkReference.Keys.grouped_all, ``LinkReference.Keys.selected_words,
      ``LinkReference.Keys.select_range, ``LinkReference.Keys.number_marked,
      ``LinkReference.Keys.dimensions, ``LinkReference.Keys.plan_at, ``LinkReference.Keys.extra_at,
      ``LinkReference.Keys.within_table, ``LinkReference.Keys.same_home, ``LinkReference.Keys.keyed_at,
      ``LinkReference.Keys.coverage, ``LinkReference.Keys.range_agrees,
      ``LinkReference.Keys.prepare_all, ``LinkReference.Keys.plan_valid,
      ``LinkReference.Keys.representable, ``LinkReference.Keys.Shard.distinct_items,
      ``LinkReference.Keys.Shard.occurs_iff, ``LinkReference.Keys.unique_sequence,
      ``LinkReference.Keys.in_sequence, ``LinkReference.Keys.live, ``LinkReference.Keys.exact_count,
      ``LinkReference.Keys.from_ranges, ``LinkReference.Keys.joined_bytes, ``LinkReference.Keys.assemble,
      ``KeyNumbers.encode_key, ``KeyNumbers.keyed_local, ``KeyNumbers.bald_resolve_names.lookup_key,
      ``LinkReference.Keys.position, ``LinkReference.Keys.masked, ``LinkReference.Keys.ranked,
      ``LinkReference.Keys.found, ``LinkReference.Keys.missing, ``LinkReference.Keys.untagged,
      ``LinkReference.Keys.agreement, ``LinkReference.Keys.same_number, ``LinkReference.Keys.published,
      ``LinkReference.Keys.rows, ``LinkReference.Keys.assigned,
      ``KeyBitmap.number_keys, ``KeyBitmap.rebase_keys, ``LinkReference.Keys.compressed,
      ``LinkReference.Keys.packed_word, ``LinkReference.Keys.population, ``LinkReference.Keys.prior_eq,
      ``LinkReference.Keys.numbered, ``LinkReference.Keys.built, ``LinkReference.Keys.resident,
      ``LinkReference.Keys.vacant, ``LinkReference.Keys.from_cells, ``LinkReference.Keys.indexed,
      ``KeyPrefix.global_bases, ``LinkReference.Keys.separate,
      ``LinkReference.Keys.bases_ok, ``LinkReference.Keys.bases_overflow,
      ``KeyNumbers.fresh_entry, ``LinkReference.Keys.probes_ok, ``LinkReference.Keys.fresh_ok,
      ``LinkReference.Keys.Extra.search_ok, ``LinkReference.Keys.Extra.intern_ok,
      ``LinkReference.Keys.Extra.scan_ok, ``LinkReference.Keys.Extra.mapped,
      ``LinkReference.Keys.distinct, ``LinkReference.Keys.Shard.injective, ``LinkReference.Keys.Shard.native,
      ``LinkReference.Keys.prepare_ok, ``LinkReference.Keys.joined, ``LinkReference.Keys.allocate,
      ``LinkReference.Keys.Allocated.number, ``LinkReference.Keys.Allocated.identity,
      ``file_numbers, ``Agrees.numbered, ``link_numbered,
      ``LinkReference.Keys.sequence_length, ``LinkReference.Keys.Allocated.read_label,
      ``owner_reads, ``destinations_length, ``Reads.projects, ``Reads.shared, ``Reads.fields,
      ``ComdatMask.mark_members, ``LinkReference.Comdat.marked, ``LinkReference.Comdat.advance,
      ``LinkReference.Comdat.success, ``LinkReference.Comdat.failure, ``LinkReference.Comdat.valid,
      ``LinkReference.Comdat.added, ``LinkReference.Comdat.collected, ``LinkReference.Comdat.surviving_ok,
      ``LinkReference.Selection.published, ``LinkReference.Selection.pending,
      ``LinkReference.Selection.inserted, ``LinkReference.Selection.initial, ``LinkReference.Selection.extend,
      ``LinkReference.Selection.eligibleAt_ok, ``LinkReference.Selection.first, ``LinkReference.Selection.pulled,
      ``LinkReference.Selection.load_ok, ``LinkReference.Selection.trace,
      ``bald_resolve_binding.merge_common, ``bald_resolve_binding.select_common,
      ``LinkBinding.Extracted.policies, ``LinkBinding.Extracted.weak_first,
      ``LinkReference.Interleaved.policies_update, ``LinkReference.Interleaved.policies_replay,
      ``LinkReference.Interleaved.policies_select, ``lld_query, ``lld_agrees, ``lld_scanned, ``scanned_with,
      ``LinkReference.Interleaved.ordinary_update, ``LinkReference.Interleaved.common_update,
      ``LinkReference.Interleaved.resumed, ``LinkReference.Interleaved.replay_ok,
      ``LinkReference.Interleaved.decision_ok, ``LinkReference.Interleaved.selected,
      ``LinkReference.Selection.merge_ok, ``LinkReference.Selection.maxima, ``LinkReference.Selection.totals,
      ``LinkReference.Selection.allocate_ok, ``LinkReference.Selection.normalize_ok, ``LinkReference.Selection.catalog_ok,
      ``CommonPack.pack_checked, ``LinkReference.Storage.step, ``LinkReference.Storage.packed,
      ``CommonPack.assign_values, ``LinkReference.Storage.resolved, ``LinkReference.Storage.assigned,
      ``LinkReference.Storage.fetched, ``LinkReference.Storage.block_values,
      ``LinkReference.Storage.target_ok, ``LinkReference.Storage.packed_target,
      ``LinkComdat.Extracted.comparator, ``LinkReference.Comdat.compared, ``LinkReference.Comdat.occupied_ok,
      ``LinkReference.Comdat.chosen, ``LinkReference.Comdat.per_shard, ``LinkReference.Comdat.combined,
      ``LinkReference.Comdat.routed_ok, ``sharded_agrees,
      ``actual, ``resolvesWith, ``resolvesUsing, ``resolves,
      ``LinkReference.Winning.fileRow, ``LinkReference.GlobalValue.decode,
      ``recovered, ``fixed, ``unmoved, ``general, ``placement_ok, ``sectionValue_ok, ``fast,
      ``fastPath, ``Base.example, ``ordinaryValue, ``assigned, ``boundary, ``route, ``coalesce, ``repeated,
      ``collected, ``Symbols.prepared,
      ``_root_.Slots.global_slot, ``LinkReference.Slots.mask, ``LinkReference.Slots.discarded,
      ``LinkReference.Slots.placement, ``LinkReference.Slots.routed,
      ``LinkReference.Slots.assign, ``LinkReference.Slots.assigned,
      ``_root_.Locals.eager.assign, ``_root_.Locals.eager.flags, ``LinkReference.Slots.fresh,
      ``LinkReference.Slots.local_flags, ``LinkReference.Slots.fill_prefix, ``LinkReference.Slots.seeded,
      ``_root_.Slots.single_global, ``_root_.Locals.eager.single_values, ``_root_.Locals.eager.single_flags,
      ``LinkReference.Slots.other_count, ``LinkReference.Slots.single,
      ``LinkReference.Slots.single_values, ``LinkReference.Slots.single_flags, ``LinkReference.Slots.single_agrees,
      ``_root_.Slots.assign_globals, ``_root_.Slots.fill_globals, ``LinkReference.Slots.fill_suffix,
      ``LinkReference.Slots.zeroed, ``LinkReference.Slots.normalized,
      ``LinkReference.Slots.fill, ``LinkReference.Slots.complete, ``LinkReference.Slots.filled,
      ``LinkReference.Slots.fetched, ``LinkReference.Slots.Base.example,
      ``same_query, ``Numbering.ownership, ``Numbering.same, ``Numbering.capacity, ``Numbering.row,
      ``LinkReference.Extracted.step_normalized, ``raw_binding, ``names_length, ``name_slot,
      ``scan_declared, ``scan_names, ``input_names, ``scan_labels, ``origin_index, ``participates,
      ``NameData.Faithful.key_value, ``NameData.Faithful.separates, ``NameData.Faithful.count,
      ``NameTable.home, ``NameTable.homes, ``NameTable.unique_count, ``NameTable.partition,
      ``NameTable.registered, ``gathered_image, ``link_gathered, ``audit_gathered, ``stripped_gathered,
      ``LinkReference.Keys.idFor_at, ``LinkReference.Keys.Allocated.direct, ``LinkReference.Keys.Allocated.file,
      ``active_slot, ``Directory.file, ``Directory.row, ``Directory.alias_iff, ``Directory.inverse,
      ``Directory.writer, ``GatheredImage.directory,
      ``ScannedImage.gathered, ``lld_gathered, ``disabled_route, ``disabled_labels, ``NameTable.disabled,
      ``NameData.read_row, ``NameData.row_index, ``NameData.resolves,
      ``scan_occurrences, ``collected_input, ``completion,
      ``indexed_row, ``scan_object, ``scan_active, ``physical_slot, ``used_row, ``used,
      ``definition_row, ``file_definitions, ``object_definitions, ``native_definitions,
      ``LinkReference.Selection.normalized_types, ``LinkReference.Selection.native_catalog,
      ``physical_selection, ``physical_scanned, ``physical_requests, ``physical_agrees, ``link_physical,
      ``Registered.agrees, ``Registered.file, ``scanned, ``link_scanned, ``audit_scanned,
      ``stripped_scanned, ``sharded_scanned,
      ``winner_query, ``missing_query, ``same_destination_iff, ``native_numbering, ``native_rows,
      ``Writer.loaded, ``Written.normal, ``Written.supplied,
      ``step_ok, ``replay, ``LinkObjects.Rows.ordered, ``all_parts,
      ``link_agrees, ``audit_agrees, ``stripped_agrees] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected dependency {ax} in {thm}"
