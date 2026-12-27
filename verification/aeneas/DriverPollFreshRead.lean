import CacheFields
import InputCacheStore
import InputCacheWriter

/-! The two relink extractions have separate foreign types. The prefix
check precedes all index work. The session reader tests inputs_only
and active_recovery even when the configuration has no record. -/
namespace LinkReference.Equivalence.DriverPollFresh
open Aeneas Aeneas.Std Result

section Header
open bald_input_cache_writer bald_input_cache_format
variable {τ : Type} [Foreign τ] [Calls τ]

theorem short (data : Slice Std.U8) (small : data.val.length < 8456) :
    CacheHeader.decode_prefix (σ := τ) data data.len = ok none := by
  have offset : ENTRIES_OFFSET = ok 8456#usize := CacheFields.entries_offset
  have lt : data.len < 8456#usize := by scalar_tac
  simp only [CacheHeader.decode_prefix,offset,bind_ok,lt,↓reduceIte]
end Header

open bald_input_cache_store bald_input_cache_state
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The effectful observations are left open. In particular this does
not assume that the cache was disabled or that the program is cold. -/
theorem poll (c : CacheSession (σ := σ)) {flag recovery}
    (atomic : core.sync.atomic.AtomicBoolAlign1U8.load c.status.inputs_only .Relaxed = ok flag)
    (active : bald_cache_session_config.Configuration.active_recovery c.configuration = ok recovery) :
    CacheRead.loaded (some c) =
      ok (if flag || recovery.isSome then none else c.configuration.loaded) := by
  have enabled : CacheRead.is_enabled (some c) = ok (!flag) := by
    change (do
      let b ← core.sync.atomic.AtomicBoolAlign1U8.load c.status.inputs_only .Relaxed
      ok (decide (¬ b = true))) = _
    rw [atomic]
    cases flag <;> simp
  change (do
    let o ← (do
      let b ← CacheRead.is_enabled (some c)
      ok (if b then some c else none))
    core.option.Option.and_then
      P.Insts.CoreOpsFunctionFnOnceTupleShared0CacheSessionOptionShared0Loaded o
      CacheSession.loaded) = _
  simp only [enabled,bind_tc_ok]
  cases flag
  · change bald_cache_session_config.Configuration.impl.loaded c.configuration = _
    unfold bald_cache_session_config.Configuration.impl.loaded
    rw [active]
    cases recovery <;> simp [core.option.Option.as_ref,core.option.Option.is_some]
  · rfl

theorem lookup {T F : Type} (fn : core.ops.function.Fn F T Std.U32) (f : F)
    {cache : CacheRead (σ := σ)} (key : bald_input_cache_format.Key)
    (size : Std.U64) (symbols : Slice T) (first : Std.Usize) (names probe : Std.U64)
    (miss : CacheRead.loaded cache = ok none) :
    bald_input_cache_store.lookup fn cache key size symbols first (names,f) probe = ok none := by
  unfold bald_input_cache_store.lookup
  rw [miss]
  simp [core.option.Try.branch,core.option.FromResidual.from_residual]

#print axioms short
#print axioms poll
#print axioms lookup
end LinkReference.Equivalence.DriverPollFresh
