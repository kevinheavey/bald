import ParseReturns
import ParseReads

/-! The functions outside the translation, which are assumed to return. -/
open Aeneas Aeneas.Std Result ParseReturns
namespace bald_input_parse

/-- Every function that the object parser calls outside the translation returns, on the arguments for which it is meant. -/
class Quiet (σ : Type) [Foreign σ] [Calls σ] : Prop where
  bald_arena_core_StorageOwner_name_hash : ∀ x0, Returns (bald_arena_core.StorageOwner.name_hash (σ := σ) x0)
  bald_input_cache_state_CacheRecorder_is_enabled : ∀ x0, Returns (bald_input_cache_state.CacheRecorder.is_enabled (σ := σ) x0)
  bald_input_name_NameHashContext_keys : ∀ x0, Returns (bald_input_name.NameHashContext.keys (σ := σ) x0)
  bald_input_parse_groups_is_aligned : ∀ x0, Returns (bald_input_parse_groups.is_aligned (σ := σ) x0)
  bald_input_parse_tables_advise_heap : ∀ x0 x1 x2, Returns (bald_input_parse_tables.advise_heap (σ := σ) x0 x1 x2)
  byte_search : ∀ b s, Returns (bald_byte_search.find (σ := σ) b s)
  bald_input_storage_LinkStorage_Insts_CoreOpsDerefDerefStorageOwner_deref : ∀ x0, Returns (bald_input_storage.LinkStorage.Insts.CoreOpsDerefDerefStorageOwner.deref (σ := σ) x0)
  bald_input_parse_tables_SymbolRules_error : ∀ LLD x0 x1 x2 x3, Returns (bald_input_parse_tables.SymbolRules.error (σ := σ) LLD x0 x1 x2 x3)
  bald_input_storage_LinkStorage_relocatable_lto_allowed : ∀ x0, Returns (bald_input_storage.LinkStorage.relocatable_lto_allowed (σ := σ) x0)
  has_ifunc : ∀ s, Returns (bald_input_storage.LinkStorage.has_ifunc_definitions (σ := σ) s)
  note_ifunc : ∀ s, Returns (bald_input_storage.LinkStorage.note_ifunc_definition (σ := σ) s)
  bald_input_storage_native_names_LinkStorage_has_native_name : ∀ x0 x1, Returns (bald_input_storage.native_names.LinkStorage.has_native_name (σ := σ) x0 x1)
  probe_hash : ∀ s, Returns (bald_input_fingerprint.probe_hash (σ := σ) s)
  /-- The relink cache answers and records. -/
  lookup : ∀ {F : Type} (inst : core.ops.function.Fn F bald_elf_abi.Sym Std.U32) c k n symbols first names probe,
    Returns (bald_input_cache_store.lookup (σ := σ) inst c k n symbols first names probe)
  record : ∀ c r, Returns (bald_input_cache_store.record (σ := σ) c r)
  /-- The classifier of a version script answers. -/
  classifier : ∀ s, ∃ o, bald_input_storage.LinkStorage.name_classifier (σ := σ) s = ok o
  class_of : ∀ c s, Returns (class_of (σ := σ) c s)
  /-- The table of section headers has an address. This cannot hold for every type: a pointer is modelled as a value of its type, and some types have none. -/
  address : ∀ s : Slice bald_elf_abi.Shdr, ∃ p a, core.slice.Slice.as_ptr (σ := σ) s = ok p ∧ RawPtr.expose_addr p = ok a
  bald_input_cache_state_incremental_enabled : ∀ x0, Returns (bald_input_cache_state.incremental_enabled (σ := σ) x0)
  stream : ∀ s, Returns (bald_input_decompress.Stream.decode (σ := σ) s)
  relocation_threads : Returns (bald_input_relocations.threads (σ := σ))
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
  cast_symbols : ∀ s, Returns (bytemuck.cast_slice (σ := σ) (bytemuck.no_uninit.NoUninit.Blanket bald_elf_abi.Sym.Insts.BytemuckPodPod)
    (bytemuck.anybitpattern.AnyBitPattern.Blanket U8.Insts.BytemuckPodPod) s)

attribute [returns ↓] Quiet.byte_search Quiet.has_ifunc Quiet.note_ifunc Quiet.probe_hash Quiet.lookup Quiet.record Quiet.class_of Quiet.cast_symbols Quiet.bald_arena_core_StorageOwner_name_hash Quiet.bald_input_cache_state_CacheRecorder_is_enabled Quiet.bald_input_name_NameHashContext_keys Quiet.bald_input_parse_groups_is_aligned Quiet.bald_input_parse_tables_advise_heap Quiet.bald_input_storage_LinkStorage_Insts_CoreOpsDerefDerefStorageOwner_deref Quiet.bald_input_parse_tables_SymbolRules_error Quiet.bald_input_storage_LinkStorage_relocatable_lto_allowed Quiet.bald_input_storage_native_names_LinkStorage_has_native_name Quiet.bald_input_cache_state_incremental_enabled Quiet.size_of Quiet.try_cast Quiet.cast_ids

end bald_input_parse
