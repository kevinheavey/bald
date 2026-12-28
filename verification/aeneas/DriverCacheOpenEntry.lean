import DriverCacheOpen
import DriverPollFreshEntry

namespace DriverCacheOpen
open Aeneas Aeneas.Std Result bald_input_cache_state
open LinkReference.Equivalence

/-- Extra types for opening, e.g. storage, borrowed paths and pending records.
For every type shared with the store translation use its representation
directly. In particular load returns the store's concrete Loaded. -/
class Extra (σ : Type) where
  types : Foreign σ

variable {σ : Type} [S : bald_input_cache_store.Foreign σ] [E : Extra σ]

scoped instance shared : Foreign σ :=
  { E.types with
    type0 := S.type0, type1 := S.type1, type3 := S.type2, type9 := S.type3
    type10 := S.type4, type12 := S.type6, type13 := S.type7, type14 := S.type8
    type15 := S.type9, type16 := S.type10
    type17 := bald_input_cache_store.bald_input_cache_format.Loaded (σ := σ)
    type21 := S.type14, type22 := S.type13, type29 := S.type15, type30 := S.type16 }

/-- CacheRecording is opaque on the store side. Only that field needs
a packing function. No conversion of paths, arguments, records or flags. -/
def project (pack : CacheRecording (σ := σ) → S.type17) (c : CacheSession (σ := σ)) :
    bald_input_cache_store.bald_input_cache_state.CacheSession (σ := σ) :=
  let cfg := c.configuration
  let s := c.status
  { rollback := c.rollback
    recording := pack c.recording
    configuration :=
      ⟨cfg.path,cfg.arguments,cfg.loaded,
        cfg.recovery.map (fun r => ⟨r.path,r.arguments,r.work,r.lazy⟩),
        cfg.recovering,cfg.capture,cfg.output_path,cfg.name_hash_keys,cfg.incremental,
        cfg.probe_digests,cfg.chroot⟩
    status := ⟨s.inputs_only,s.copy_hash_enabled,s.replan_allowed,s.null_allowed,
      s.rename_allowed,s.fast_relink_committed,s.recent_fast_relink,s.stale,
      s.settled_output,s.output_restored,s.published_seal,s.digests⟩ }

variable [Calls σ] [bald_input_cache_store.Calls σ]

/-- Caller supplies path resolution for the chosen mode, the load leaf
on that OS path, and the two polling observations. The constructor
provenance required by fromLoad follows from the extracted call. -/
theorem fromOpen (fs : CoreLink.Files) (s : DriverFreshExits.State)
    (decode : ByteArray → Option (bald_input_cache_format.Loaded (σ := σ)))
    (pack : CacheRecording (σ := σ) → S.type17)
    {store : bald_input_storage.LinkStorage (σ := σ)} {mode : bald_env.CacheMode (σ := σ)}
    {out : std.path.Path (σ := σ)} {a b d : Std.U64} {inc : Bool}
    {cache : Option (CacheSession (σ := σ))}
    (run : open_for_output store mode out a b d inc = ok cache)
    (osPath : std.path.Path (σ := σ) → String)
    (resolve : ∀ buf path, Selected mode out buf →
      std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref buf = ok path →
      s.cache = some (osPath path))
    (leaf : ∀ path row, bald_input_cache_format.load store path = ok row →
      row = (fs.read (osPath path)).bind decode)
    (observe : ∀ c, cache = some c → ∃ flag recovery,
      bald_input_cache_store.core.sync.atomic.AtomicBoolAlign1U8.load c.status.inputs_only
        .Relaxed = ok flag ∧
      bald_input_cache_store.bald_cache_session_config.Configuration.active_recovery
        (project pack c).configuration = ok recovery) :
    DriverPollFresh.Source fs {s with decode := fun b => (decode b).isSome}
      (cache.map (project pack)) ∧
    ∀ c, cache.map (project pack) = some c → c.configuration.incremental = inc := by
  constructor
  · apply DriverPollFresh.fromLoad fs s decode
    · intro target h
      obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨sel,_,_,p,_,view,_,_,_,read⟩ := opened (run.trans (congrArg ok hc))
      rw [resolve _ _ sel view]
      exact leaf _ _ read
    · intro target h
      obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp h
      exact observe c hc
  · intro target h
    obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp h
    exact (opened (run.trans (congrArg ok hc))).2.1

#print axioms fromOpen
end DriverCacheOpen
