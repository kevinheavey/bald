module
public import Aeneas
@[expose] public section

/-! Only the size of the deletion map is queried on the ordinary path.
The other external types below pass through unchanged. -/
namespace Locals

/-- A flag slot is either uninitialized or contains exactly one byte. -/
abbrev core.mem.maybe_uninit.MaybeUninit (T : Type) := Option T

structure std.collections.hash.map.HashMap (K : Type) (V : Type) (S : Type) (A : Type) where size : Aeneas.Std.Usize
structure alloc.rcs.arc.Arc (T : Type) where token : Nat
structure anyhow.Error where token : Nat
structure bald_address_domains.Lma where token : Nat
structure bald_address_domains.FileOffset where token : Nat
structure bald_eh_frame_rewrite.Record where token : Nat
structure bald_input_decompress.sections.Overrides where token : Nat
structure bald_input_facts.section_sizes.SectionSizes where token : Nat
structure bald_input_facts.symbol_features.SymbolFeatures where token : Nat
structure bald_input_origin.Origin where token : Nat
structure bald_input_relocations.lazy.LazyRelocations where token : Nat
structure bald_input_relocations.RelaTables where token : Nat
structure bald_input_storage.LinkStorage where token : Nat
structure bald_input_types.ComdatGroupId where token : Nat
structure bald_input_types.SectionNameLength where token : Nat
structure bald_input_types.CacheRecordId where token : Nat
structure bald_section_class.SectionClass where token : Nat
structure bald_section_class.features.NameFlags where token : Nat
structure bald_section_class.features.SectionFeatures where token : Nat
structure bald_performance_policy.merge.MergePolicy where token : Nat
structure bald_layout_placement.SectionDels where token : Nat
structure bald_layout_merge_types.MergeMapId where token : Nat
structure bald_parallel_write.SeededOnce (S : Type) (T : Type) where token : Nat
structure bald_merge_radix.PreparedOffsetMap where token : Nat
structure bald_layout_merge_types.LazyFrags where token : Nat
structure bald_output_section_bits.ScriptInputPolicy where token : Nat
structure bald_output_section_bits.BackendMetadata where token : Nat
structure bald_output_section_bits.HostedInputs where token : Nat
structure bald_layout_merge_types.SectionOrigin where token : Nat
structure bald_layout_script_types.EhFrameFragmentId where token : Nat

end Locals
