import ParseReturns
import ParseReads

/-! The functions outside the translation, which are assumed to return. -/
open Aeneas Aeneas.Std Result ParseReturns
namespace bald_input_parse

/-- Every function that the object parser calls outside the translation returns, on the arguments for which it is meant. -/
class Quiet (σ : Type) [Foreign σ] [Calls σ] : Prop where
  bald_arena_core_StorageOwner_name_hash : ∀ x0, Returns (bald_arena_core.StorageOwner.name_hash (σ := σ) x0)
  bald_input_cache_state_CacheRecorder_is_enabled : ∀ x0, Returns (bald_input_cache_state.CacheRecorder.is_enabled (σ := σ) x0)
  bald_input_name_c_str_hash2 : ∀ keys names off, off.val < names.val.length → Returns (bald_input_name.c_str_hash2 (σ := σ) keys names off)
  bald_input_name_NameHashContext_keys : ∀ x0, Returns (bald_input_name.NameHashContext.keys (σ := σ) x0)
  bald_input_parse_groups_is_aligned : ∀ x0, Returns (bald_input_parse_groups.is_aligned (σ := σ) x0)
  bald_input_parse_tables_advise_heap : ∀ x0 x1 x2, Returns (bald_input_parse_tables.advise_heap (σ := σ) x0 x1 x2)
  bald_input_parse_tables_has_version : ∀ x0 x1, Returns (bald_input_parse_tables.has_version (σ := σ) x0 x1)
  bald_input_storage_LinkStorage_Insts_CoreOpsDerefDerefStorageOwner_deref : ∀ x0, Returns (bald_input_storage.LinkStorage.Insts.CoreOpsDerefDerefStorageOwner.deref (σ := σ) x0)
  bald_input_parse_tables_SymbolRules_error : ∀ LLD x0 x1 x2 x3, Returns (bald_input_parse_tables.SymbolRules.error (σ := σ) LLD x0 x1 x2 x3)
  bald_input_storage_LinkStorage_relocatable_lto_allowed : ∀ x0, Returns (bald_input_storage.LinkStorage.relocatable_lto_allowed (σ := σ) x0)
  bald_input_storage_LinkStorage_note_ifunc_definitions : ∀ x0 x1, Returns (bald_input_storage.LinkStorage.note_ifunc_definitions (σ := σ) x0 x1)
  bald_input_storage_native_names_LinkStorage_has_native_name : ∀ x0 x1, Returns (bald_input_storage.native_names.LinkStorage.has_native_name (σ := σ) x0 x1)
  lookup_cache : ∀ x0 x1 x2 x3, Returns (lookup_cache (σ := σ) x0 x1 x2 x3)
  version_codes : ∀ x0 x1 x2, Returns (version_codes (σ := σ) x0 x1 x2)
  record_tables : ∀ x0 x1 x2 x3 x4 x5, Returns (record_tables (σ := σ) x0 x1 x2 x3 x4 x5)
  section_sizes : ∀ x0 x1, Returns (section_sizes (σ := σ) x0 x1)
  bald_input_cache_state_incremental_enabled : ∀ x0, Returns (bald_input_cache_state.incremental_enabled (σ := σ) x0)
  /-- The search for a zero byte stays inside the text. -/
  nul_len : ∀ s, ∃ n, bald_input_name.nul_len (σ := σ) s = ok n ∧ n.val ≤ s.val.length
  /-- Only the addends of a big-endian file need this. -/
  rotate : ∀ (s : Slice Std.U8) (n : Std.Usize), n.val ≤ s.val.length → Returns (core.slice.Slice.rotate_right (σ := σ) s n)
  stream : ∀ s, Returns (bald_input_decompress.Stream.decode (σ := σ) s)
  /-- The walk over the rows of a table returns if its visitor does. -/
  maxima : ∀ {T : Type} (inst : core.ops.function.FnMut T bald_elf_abi.Rela Unit) rows v, (∀ c x, Returns (inst.call_mut c x)) →
    Returns (bald_reloc_records.bounds.maxima (σ := σ) inst rows v)
  /-- The search for a table with a bad row finds one of the tables, or none. -/
  first_bad : ∀ par nm n l, ∃ o, bald_input_relocations.first_bad (σ := σ) par nm n l = ok o ∧ ∀ i, o = some i → i.val < l.val.length
  /-- The size of a type is known. -/
  size_of : ∀ T, Returns (core.mem.size_of (σ := σ) T)
  /-- A cast of whole values returns. -/
  try_cast : ∀ {T : Type} (pod : bytemuck.pod.Pod T) s, Returns (bytemuck.try_cast_slice (σ := σ)
    (bytemuck.no_uninit.NoUninit.Blanket U8.Insts.BytemuckPodPod) (bytemuck.anybitpattern.AnyBitPattern.Blanket pod) s)
  cast : ∀ {T : Type} (pod : bytemuck.pod.Pod T) (s : Slice Std.U8), (∀ n, core.mem.size_of (σ := σ) T = ok n → n.val ∣ s.val.length) →
    Returns (bytemuck.cast_slice (σ := σ) (bytemuck.no_uninit.NoUninit.Blanket U8.Insts.BytemuckPodPod)
      (bytemuck.anybitpattern.AnyBitPattern.Blanket pod) s)
  cast_ids : ∀ s, Returns (bytemuck.cast_slice (σ := σ) (bytemuck.no_uninit.NoUninit.Blanket U32.Insts.BytemuckPodPod)
    (bytemuck.anybitpattern.AnyBitPattern.Blanket bald_input_types.SectionId.Insts.BytemuckPodPod) s)

attribute [returns ↓] Quiet.bald_arena_core_StorageOwner_name_hash Quiet.bald_input_cache_state_CacheRecorder_is_enabled Quiet.bald_input_name_NameHashContext_keys Quiet.bald_input_parse_groups_is_aligned Quiet.bald_input_parse_tables_advise_heap Quiet.bald_input_parse_tables_has_version Quiet.bald_input_storage_LinkStorage_Insts_CoreOpsDerefDerefStorageOwner_deref Quiet.bald_input_parse_tables_SymbolRules_error Quiet.bald_input_storage_LinkStorage_relocatable_lto_allowed Quiet.bald_input_storage_LinkStorage_note_ifunc_definitions Quiet.bald_input_storage_native_names_LinkStorage_has_native_name Quiet.lookup_cache Quiet.version_codes Quiet.record_tables Quiet.bald_input_cache_state_incremental_enabled Quiet.section_sizes Quiet.size_of Quiet.try_cast Quiet.cast_ids

end bald_input_parse
