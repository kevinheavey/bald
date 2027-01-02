module
public import Aeneas
@[expose] public section

/-! Types that the ordinary global slot path only carries through. -/
namespace Slots

structure core.sync.atomic.private.Align1 (T : Type) where token : Nat
structure core.sync.atomic.private.Align8 (T : Type) where token : Nat
structure core.sync.atomic.Atomic (T : Type) (Clause0_Storage : Type) where token : Nat
structure alloc.rcs.arc.Arc (T : Type) where token : Nat
structure bald_layout_merge_types.OutputSectionId where token : Nat
structure bald_aarch64_memtag.relocations.Tags where token : Nat
structure bald_address_domains.Lma where token : Nat
structure bald_address_domains.FileOffset where token : Nat
structure bald_arm_attributes.Summary where token : Nat
structure bald_arm_symbol_state.MappedStates where token : Nat
structure bald_comdat_twins.index.TwinIndex where token : Nat
structure bald_eh_frame_rewrite.Record where token : Nat
structure bald_folded_sections.FoldedSections where token : Nat
structure bald_gc_edges.parent.ParentWord where token : Nat
structure bald_global_name.ShortBytes where
  token : Nat
  len : Aeneas.Std.U32
structure bald_got_types.GotTable where token : Nat
structure bald_got_types.GotOffset where token : Nat
structure bald_input_decompress.sections.Overrides where token : Nat
structure bald_input_facts.section_sizes.SectionSizes where token : Nat
structure bald_input_facts.symbol_features.SymbolFeatures where token : Nat
structure bald_input_name.NameHashKeys where token : Nat
structure bald_input_origin.Origin where token : Nat
structure bald_input_relocations.lazy.LazyRelocations where token : Nat
structure bald_input_relocations.RelaTables where token : Nat
structure bald_input_storage.LinkStorage where token : Nat
structure bald_input_storage.ArenaAlloc where token : Nat
structure bald_input_types.LocalFrames where token : Nat
structure bald_input_types.ComdatGroupId where token : Nat
structure bald_input_types.DynamicSymbolId where token : Nat
structure bald_input_types.InputSectionId where token : Nat
structure bald_input_types.SectionRelocationId where token : Nat
structure bald_input_types.SectionNameLength where token : Nat
structure bald_input_types.CacheRecordId where token : Nat
structure bald_layout_address_dependence.AddressDependence where token : Nat
structure bald_script_sections.InputSpecId where token : Nat
structure bald_section_class.SectionClass where token : Nat
structure bald_section_class.features.NameFlags where token : Nat
structure bald_section_class.features.SectionFeatures where token : Nat
structure bald_iplt_table.IpltSlotId where token : Nat
structure bald_sframe.Plan where token : Nat
structure bald_layout_records.GnuProperty where token : Nat
structure bald_layout_script_types.EhFrameFragmentId where token : Nat
structure bald_par.Once (T : Type) where token : Nat
structure bald_layout_placement.merge.MergeRows where token : Nat
structure bald_layout_merge_types.MergeWritePlan where token : Nat
structure bald_output_section_bits.ScriptInputPolicy where token : Nat
structure bald_output_section_bits.BackendMetadata where token : Nat
structure bald_output_section_bits.HostedInputs where token : Nat
structure bald_layout_merge_types.SectionOrigin where token : Nat
structure bald_reloc_recovery_records.DirectSites where token : Nat
structure bald_layout_types.DynStringOffset where token : Nat
structure bald_layout_types.CopyRelocationId where token : Nat
structure bald_layout_types.PltSlotId where token : Nat
structure bald_script_name.Name where token : Nat
structure bald_script_expr.AssignId where token : Nat
structure bald_layout_insert_contract.bounds.Bounds where token : Nat
structure bald_layout_placement.Deletions where token : Nat
structure bald_resolve_names.ShardEntry where token : Nat
structure bald_resolve_names.KeyedNames where token : Nat
structure hashbrown_1.table.HashTable (T : Type) (A : Type) where token : Nat
structure bald_resolve_types.UniqueState where token : Nat
structure bald_resolve_types.RejectedSymbols where token : Nat

end Slots
