module
public import Aeneas
@[expose] public section

/-! Environment for the translated x86-64 relocation dispatcher.
A field whose contents are never inspected has a distinct handle type.
The file, section and symbol identifiers are translated from Rust. -/
open Aeneas Aeneas.Std Result

namespace Direct

inductive anyhow.Error where
  | bounds
  | range
  | unsupported

structure std.collections.hash.map.HashMap (K : Type) (V : Type) (S : Type) (A : Type) where token : Nat
structure std.collections.hash.set.HashSet (T : Type) (S : Type) (A : Type) where token : Nat
structure alloc.rcs.arc.Arc (T : Type) where token : Nat
structure bald_aarch64_memtag.relocations.Tags where token : Nat
structure bald_address_domains.Lma where token : Nat
structure bald_address_domains.FileOffset where token : Nat
structure bald_args_diagnostics.Diagnostics where token : Nat
structure bald_comdat_twins.index.TwinIndex where token : Nat
structure bald_folded_sections.FoldedSections where token : Nat
structure bald_gc_edges.parent.ParentWord where token : Nat
structure bald_global_name.NamePtr where token : Nat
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
structure bald_section_class.SectionClass where token : Nat
structure bald_section_class.features.NameFlags where token : Nat
structure bald_section_class.features.SectionFeatures where token : Nat
structure bald_iplt_table.IpltSlotId where token : Nat
structure bald_layout_merge_types.OutputSectionId where token : Nat
structure bald_layout_merge_types.SectionOrigin where token : Nat
structure bald_output_section_bits.ScriptInputPolicy where token : Nat
structure bald_output_section_bits.BackendMetadata where token : Nat
structure bald_output_section_bits.HostedInputs where token : Nat
structure bald_layout_merge_types.FragMap where token : Nat
structure bald_layout_placement.PlacementTarget where token : Nat
structure bald_layout_placement.Deletions where token : Nat
structure bald_layout_types.PltSlotId where token : Nat
structure bald_resolve_types.DynamicSource where token : Nat
structure bald_resolve_types.RejectedSymbols where token : Nat
structure bald_resolve_types.GlobalValues where token : Nat
structure bald_resolve_types.UniqueState where token : Nat
structure hashbrown_1.table.HashTable (T : Type) (A : Type) where token : Nat
structure bald_resolve_names.KeyedNames where token : Nat
structure bald_resolve_names.ShardEntry where token : Nat
structure bald_veneer_routes.VeneerRoutes where token : Nat
structure bald_veneer_routes.calls.CallRoutes where token : Nat
structure bald_par.Once (T : Type) where token : Nat
structure bald_reloc_recovery_records.DirectSites where token : Nat
structure bald_output_apply_types.OutputRange where token : Nat
structure bald_veneer_routes.ShardedLookup where token : Nat

end Direct
