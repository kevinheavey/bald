import ParseReturns
import ParseReads

/-! The functions outside the translation, which are assumed to return. -/
open Aeneas Aeneas.Std Result ParseReturns
namespace bald_input_parse

/-- Every function that the object parser calls outside the translation returns, on the arguments for which it is meant. -/
class Quiet (σ : Type) [Foreign σ] [Calls σ] : Prop where
  bald_arena_core_StorageOwner_name_hash : ∀ x0, Returns (bald_arena_core.StorageOwner.name_hash (σ := σ) x0)
  bald_elf_amdgpu_SHN_AMDGPU_LDS : Returns (bald_elf_amdgpu.SHN_AMDGPU_LDS (σ := σ))
  bald_error_implementation_message : ∀ x0, Returns (bald_error.implementation.message (σ := σ) x0)
  bald_error_implementation_anyhow_context_message : ∀ x0 x1, Returns (bald_error.implementation.anyhow_context_message (σ := σ) x0 x1)
  bald_input_cache_state_CacheRecorder_read : ∀ x0, Returns (bald_input_cache_state.CacheRecorder.read (σ := σ) x0)
  bald_input_cache_state_CacheRecorder_is_enabled : ∀ x0, Returns (bald_input_cache_state.CacheRecorder.is_enabled (σ := σ) x0)
  bald_input_ppc64_opd_needs_toc_normalization : ∀ x0, Returns (bald_input_ppc64_opd.needs_toc_normalization (σ := σ) x0)
  bald_input_elf32_transcode : ∀ x0 x1 x2 x3, Returns (bald_input_elf32.transcode (σ := σ) x0 x1 x2 x3)
  bald_input_name_c_str : ∀ x0 x1, Returns (bald_input_name.c_str (σ := σ) x0 x1)
  bald_input_name_c_str_hash2 : ∀ keys names off, off.val < names.val.length → Returns (bald_input_name.c_str_hash2 (σ := σ) keys names off)
  bald_input_name_NameHashContext_keys : ∀ x0, Returns (bald_input_name.NameHashContext.keys (σ := σ) x0)
  bald_input_parse_groups_is_aligned : ∀ x0, Returns (bald_input_parse_groups.is_aligned (σ := σ) x0)
  bald_input_types_SectionId_Insts_CoreCloneClone_clone : ∀ x0, Returns (bald_input_types.SectionId.Insts.CoreCloneClone.clone x0)
  bald_input_types_ComdatGroup_Insts_CoreCloneClone_clone : ∀ x0, Returns (bald_input_types.ComdatGroup.Insts.CoreCloneClone.clone x0)
  bald_input_parse_tables_advise_heap : ∀ x0 x1 x2, Returns (bald_input_parse_tables.advise_heap (σ := σ) x0 x1 x2)
  bald_input_scan_validate_large_object : ∀ x0 x1, Returns (bald_input_scan.validate_large_object (σ := σ) x0 x1)
  bald_input_types_SectionNameLength_LAZY : Returns (bald_input_types.SectionNameLength.LAZY (σ := σ))
  bald_input_section_classify_MeasuredNames_Insts_CoreDefaultDefault_default : Returns (bald_input_section_classify.MeasuredNames.Insts.CoreDefaultDefault.default)
  bald_input_parse_tables_bad_section_header : ∀ x0 x1 x2 x3, Returns (bald_input_parse_tables.bad_section_header (σ := σ) x0 x1 x2 x3)
  bald_input_parse_tables_truncated_section : ∀ x0 x1 x2 x3, Returns (bald_input_parse_tables.truncated_section (σ := σ) x0 x1 x2 x3)
  bald_input_scan_gcc_offload_options : ∀ x0, Returns (bald_input_scan.gcc_offload_options (σ := σ) x0)
  bald_input_parse_tables_has_version : ∀ x0 x1, Returns (bald_input_parse_tables.has_version (σ := σ) x0 x1)
  bald_input_storage_LinkStorage_Insts_CoreOpsDerefDerefStorageOwner_deref : ∀ x0, Returns (bald_input_storage.LinkStorage.Insts.CoreOpsDerefDerefStorageOwner.deref (σ := σ) x0)
  bald_input_parse_tables_observe_common : ∀ x0 x1, Returns (bald_input_parse_tables.observe_common (σ := σ) x0 x1)
  bald_input_policy_symbol : ∀ x0 x1, Returns (bald_input_policy.symbol (σ := σ) x0 x1)
  bald_input_parse_tables_SymbolRules_error : ∀ LLD x0 x1 x2 x3, Returns (bald_input_parse_tables.SymbolRules.error (σ := σ) LLD x0 x1 x2 x3)
  bald_input_storage_LinkStorage_relocatable_lto_allowed : ∀ x0, Returns (bald_input_storage.LinkStorage.relocatable_lto_allowed (σ := σ) x0)
  bald_input_storage_LinkStorage_note_ifunc_definitions : ∀ x0 x1, Returns (bald_input_storage.LinkStorage.note_ifunc_definitions (σ := σ) x0 x1)
  bald_input_storage_is_missing_thin_member : ∀ x0, Returns (bald_input_storage.is_missing_thin_member (σ := σ) x0)
  bald_input_storage_native_names_LinkStorage_has_native_name : ∀ x0 x1, Returns (bald_input_storage.native_names.LinkStorage.has_native_name (σ := σ) x0 x1)
  usable_cache_key : ∀ x0 x1, Returns (usable_cache_key (σ := σ) x0 x1)
  lookup_cache : ∀ x0 x1 x2 x3, Returns (lookup_cache (σ := σ) x0 x1 x2 x3)
  version_codes : ∀ x0 x1 x2, Returns (version_codes (σ := σ) x0 x1 x2)
  record_tables : ∀ x0 x1 x2 x3 x4 x5, Returns (record_tables (σ := σ) x0 x1 x2 x3 x4 x5)
  section_sizes : ∀ x0 x1, Returns (section_sizes (σ := σ) x0 x1)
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

attribute [returns ↓] Quiet.bald_input_name_c_str Quiet.bald_arena_core_StorageOwner_name_hash Quiet.bald_elf_amdgpu_SHN_AMDGPU_LDS Quiet.bald_error_implementation_message Quiet.bald_error_implementation_anyhow_context_message Quiet.bald_input_cache_state_CacheRecorder_read Quiet.bald_input_cache_state_CacheRecorder_is_enabled Quiet.bald_input_ppc64_opd_needs_toc_normalization Quiet.bald_input_elf32_transcode Quiet.bald_input_name_NameHashContext_keys Quiet.bald_input_parse_groups_is_aligned Quiet.bald_input_types_SectionId_Insts_CoreCloneClone_clone Quiet.bald_input_types_ComdatGroup_Insts_CoreCloneClone_clone Quiet.bald_input_parse_tables_advise_heap Quiet.bald_input_scan_validate_large_object Quiet.bald_input_types_SectionNameLength_LAZY Quiet.bald_input_section_classify_MeasuredNames_Insts_CoreDefaultDefault_default Quiet.bald_input_parse_tables_bad_section_header Quiet.bald_input_parse_tables_truncated_section Quiet.bald_input_scan_gcc_offload_options Quiet.bald_input_parse_tables_has_version Quiet.bald_input_storage_LinkStorage_Insts_CoreOpsDerefDerefStorageOwner_deref Quiet.bald_input_parse_tables_observe_common Quiet.bald_input_policy_symbol Quiet.bald_input_parse_tables_SymbolRules_error Quiet.bald_input_storage_LinkStorage_relocatable_lto_allowed Quiet.bald_input_storage_LinkStorage_note_ifunc_definitions Quiet.bald_input_storage_is_missing_thin_member Quiet.bald_input_storage_native_names_LinkStorage_has_native_name Quiet.usable_cache_key Quiet.lookup_cache Quiet.version_codes Quiet.record_tables Quiet.section_sizes Quiet.size_of Quiet.try_cast Quiet.cast_ids

end bald_input_parse
