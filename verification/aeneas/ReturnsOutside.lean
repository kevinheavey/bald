import ParseReturns
import ParseReads

/-! The functions outside the translation, which are assumed to return. -/
open Aeneas Aeneas.Std Result ParseReturns
namespace bald_input_parse

/-! Reading a setting of the link returns, and so does noting one. The settings are atomic flags, which the translation models as values. -/
section
variable {σ : Type} [Foreign σ]
open bald_input_storage bald_input_cache_state

/-- Unfold the reader of a flag. -/
local macro "flag " f:ident : tactic => `(tactic| (unfold $f; simp only [alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref,
  core.sync.atomic.AtomicBoolAlign1U8.load,core.sync.atomic.AtomicBoolAlign1U8.store,bind_ok]; exact value))

@[returns ↓] theorem owner_returns {s} : Returns (LinkStorage.Insts.CoreOpsDerefDerefStorageOwner.deref (σ := σ) s) := ⟨_,rfl⟩
@[returns ↓] theorem hashing_returns {o} : Returns (bald_arena_core.StorageOwner.name_hash (σ := σ) o) := by flag bald_arena_core.StorageOwner.name_hash
@[returns ↓] theorem slim_flag {s} : Returns (LinkStorage.relocatable_lto_allowed (σ := σ) s) := by flag LinkStorage.relocatable_lto_allowed
@[returns ↓] theorem ifunc_flag {s} : Returns (LinkStorage.has_ifunc_definitions (σ := σ) s) := by flag LinkStorage.has_ifunc_definitions
@[returns ↓] theorem gc_flag {s} : Returns (LinkStorage.gc_names_enabled (σ := σ) s) := by flag LinkStorage.gc_names_enabled
@[returns ↓] theorem overlap_flag {s} : Returns (LinkStorage.overlap_debug (σ := σ) s) := by flag LinkStorage.overlap_debug
@[returns ↓] theorem defer_flag {s} : Returns (LinkStorage.defer_debug (σ := σ) s) := by flag LinkStorage.defer_debug
@[returns ↓] theorem note_ifunc_returns {s} : Returns (LinkStorage.note_ifunc_definition (σ := σ) s) := by
  unfold LinkStorage.note_ifunc_definition
  refine step ifunc_flag fun _ _ => either (fun _ => value) fun _ => ?_
  simp only [alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref,core.sync.atomic.AtomicBoolAlign1U8.store,bind_ok]
  exact value
theorem reader_enabled {c} : Returns (CacheRead.is_enabled (σ := σ) c) := by
  unfold CacheRead.is_enabled
  cases c with
  | none => exact value
  | some c =>
    simp only [core.option.Option.is_some_and,CacheRead.is_enabled.closure.Insts.CoreOpsFunctionFnOnceTupleShared0CacheSessionBool.call_once,
      core.sync.atomic.AtomicBoolAlign1U8.load,bind_ok]
    exact value
@[returns ↓] theorem enabled_returns {c} : Returns (CacheRecorder.is_enabled (σ := σ) c) := by
  unfold CacheRecorder.is_enabled
  exact step ⟨_,rfl⟩ fun _ _ => reader_enabled
@[returns ↓] theorem incremental_returns {c} : Returns (incremental_enabled (σ := σ) c) := by
  unfold incremental_enabled
  cases c with
  | none => exact value
  | some c =>
    simp only [core.option.Option.is_some_and,incremental_enabled.closure.Insts.CoreOpsFunctionFnOnceTupleShared1CacheSessionBool.call_once]
    exact either (fun _ => reader_enabled) fun _ => value
end

/-- Every function that the object parser calls outside the translation returns, on the arguments for which it is meant. -/
class Quiet (σ : Type) [Foreign σ] [Calls σ] : Prop where
  bald_input_name_NameHashContext_keys : ∀ x0, Returns (bald_input_name.NameHashContext.keys (σ := σ) x0)
  bald_input_parse_groups_is_aligned : ∀ x0, Returns (bald_input_parse_groups.is_aligned (σ := σ) x0)
  bald_input_parse_tables_advise_heap : ∀ x0 x1 x2, Returns (bald_input_parse_tables.advise_heap (σ := σ) x0 x1 x2)
  byte_search : ∀ b s, Returns (bald_byte_search.find (σ := σ) b s)
  bald_input_parse_tables_SymbolRules_error : ∀ LLD x0 x1 x2 x3, Returns (bald_input_parse_tables.SymbolRules.error (σ := σ) LLD x0 x1 x2 x3)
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
  address : ∀ s : Slice bald_elf_abi.Shdr, ∃ p a, core.slice.Slice.as_ptr (σ := σ) s = ok p ∧ core.ptr.const_ptr.RawPtrConstT.addr (σ := σ) p = ok a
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

attribute [returns ↓] Quiet.byte_search Quiet.probe_hash Quiet.lookup Quiet.record Quiet.class_of Quiet.cast_symbols Quiet.bald_input_name_NameHashContext_keys Quiet.bald_input_parse_groups_is_aligned Quiet.bald_input_parse_tables_advise_heap Quiet.bald_input_parse_tables_SymbolRules_error Quiet.bald_input_storage_native_names_LinkStorage_has_native_name Quiet.size_of Quiet.try_cast Quiet.cast_ids

end bald_input_parse
