import LinkComdatWriters
import LinkSlotSingle
import LinkKeyRows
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
import LinkBatchUsed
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
      ``LinkReference.Native.valid, ``LinkReference.Native.selected, ``LinkReference.Native.encode_ok,
      ``_root_.Locals.ordinary_address, ``LinkReference.LocalValue.liveAddress,
      ``LinkReference.LocalValue.missingOutput, ``LinkReference.LocalValue.specialAddress,
      ``LinkReference.LocalValue.absoluteAddress,
      ``LinkReference.LocalValue.loaded, ``LinkReference.LocalValue.placed, ``LinkReference.LocalValue.found,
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
      ``recovered, ``fixed, ``unmoved, ``general, ``sectionValue_ok, ``fast,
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
      ``LinkReference.Slots.uninitialized, ``LinkReference.Slots.normalized,
      ``LinkReference.Slots.fill, ``LinkReference.Slots.complete, ``LinkReference.Slots.filled,
      ``LinkReference.Slots.fetched, ``LinkReference.Slots.Base.example,
      ``same_query, ``Numbering.ownership, ``Numbering.same, ``Numbering.capacity, ``Numbering.row,
      ``LinkReference.Extracted.step_normalized, ``raw_binding, ``names_length, ``name_slot,
      ``scan_declared, ``scan_names, ``input_names, ``scan_labels, ``origin_index, ``participates,
      ``indexed_row, ``scan_object, ``scan_active, ``physical_slot, ``used_row, ``used,
      ``definition_row, ``file_definitions, ``object_definitions, ``native_definitions,
      ``LinkReference.Selection.normalized_types, ``LinkReference.Selection.native_catalog,
      ``physical_selection, ``physical_scanned, ``physical_requests, ``physical_agrees, ``link_physical,
      ``Registered.agrees, ``Registered.file, ``scanned, ``link_scanned, ``audit_scanned,
      ``stripped_scanned, ``sharded_scanned,
      ``winner_query, ``missing_query, ``same_destination_iff, ``native_numbering, ``native_rows,
      ``step_ok, ``replay, ``LinkObjects.Rows.ordered, ``all_parts,
      ``link_agrees, ``audit_agrees, ``stripped_agrees] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected dependency {ax} in {thm}"
