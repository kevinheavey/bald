import DriverPollFresh
import DriverPollFreshRead

/-! Interface at open_for_output. With no redirect, --cache or BALD_CACHE,
bald_env::cache chooses Default. The default path for the named output
is external, as are namespace binding, mapping, and the rest of load.
The model's decode bit describes availability of a loaded record, before
inputs_only and recovery filter it. -/
namespace LinkReference.Equivalence.DriverPollFresh
open CoreLink (Files)
open DriverRouteEvidence.Witness (j1)
open Aeneas Aeneas.Std Result
open bald_input_cache_store bald_input_cache_state
variable {fs : Files} {xs : List String} {s : DriverFreshExits.State}
  {σ : Type} [Foreign σ] [Calls σ]

/-- Only forward provenance from the primary configuration. A successful
open need not exist. The cache may have been dropped or filtered. -/
structure Source (fs : Files) (s : DriverFreshExits.State)
    (cache : CacheRead (σ := σ)) : Prop where
  origin : ∀ c, cache = some c → ∀ record, c.configuration.loaded = some record →
    ∃ path bytes, s.cache = some path ∧ fs.read path = some bytes ∧ s.decode bytes = true
  observations : ∀ c, cache = some c → ∃ flag recovery,
    core.sync.atomic.AtomicBoolAlign1U8.load c.status.inputs_only .Relaxed = ok flag ∧
    bald_cache_session_config.Configuration.active_recovery c.configuration = ok recovery

/-- Instantiate provenance at the constructor handoff. The argument to
Configuration::new is load(storage, path), before any recovery filter.
Represent open/map/validation failures by none. No condition on the
decoder's answers, namespace success, or configuration.incremental. -/
theorem fromLoad (fs : Files) (s : DriverFreshExits.State)
    (decode : ByteArray → Option (bald_input_cache_format.Loaded (σ := σ)))
    (cache : CacheRead (σ := σ))
    (stored : ∀ c, cache = some c →
      c.configuration.loaded = (s.cache.bind fs.read).bind decode)
    (observe : ∀ c, cache = some c → ∃ flag recovery,
      core.sync.atomic.AtomicBoolAlign1U8.load c.status.inputs_only .Relaxed = ok flag ∧
      bald_cache_session_config.Configuration.active_recovery c.configuration = ok recovery) :
    Source fs {s with decode := fun b => (decode b).isSome} cache := by
  refine ⟨?_,observe⟩
  intro c hc record found
  rw [stored c hc] at found
  obtain ⟨b,file,decoded⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨path,resolved,read⟩ := Option.bind_eq_some_iff.mp file
  exact ⟨path,b,resolved,read,by simp [decoded]⟩

theorem entry {cache : CacheRead (σ := σ)} (src : Source fs s cache)
    (cold : DriverFreshExits.loaded fs s = false) : CacheRead.loaded cache = ok none := by
  cases cache with
  | none => simp [CacheRead.loaded,core.option.Option.filter,core.option.Option.and_then]
  | some c =>
    obtain ⟨flag,recovery,a,b⟩ := src.observations c rfl
    rw [poll c a b]
    cases e : c.configuration.loaded with
    | none => simp
    | some record =>
      obtain ⟨_,_,path,read,yes⟩ := src.origin c rfl record e
      simp [DriverFreshExits.loaded,path,read,yes] at cold

/-- The absent-file route needs no assumption on format decoding. -/
theorem missing {cache : CacheRead (σ := σ)} (h : DriverScopeDisk.Scope fs xs)
    (src : Source fs s cache) (absent : Missing fs s.cache) :
    CacheRead.loaded cache = ok none ∧ DriverFreshExits.Guards fs s j1 ∧
    ∀ pool, DriverFreshExits.branch fs s j1 pool = .proceed false := by
  have cold : DriverFreshExits.loaded fs s = false := by
    simp [DriverFreshExits.loaded,Missing.bind absent]
  exact ⟨entry src cold,guards h cold,DriverFreshExits.proceeds (guards h cold)⟩

section Header
open bald_input_cache_writer.bald_input_cache_format
variable {τ : Type} [bald_input_cache_writer.Foreign τ] [bald_input_cache_writer.Calls τ]

/-- load uses CacheHeader::decode(data)? before installing any keys.
Only length preservation is needed here from the mapping of the file. -/
def RequiresHeader (τ : Type) [bald_input_cache_writer.Foreign τ]
    [bald_input_cache_writer.Calls τ] (decode : ByteArray → Bool) : Prop :=
  ∀ b, decode b = true → ∃ data : Slice Std.U8, data.val.length = b.size ∧
    ∃ header, CacheHeader.decode_prefix (σ := τ) data data.len = ok (some header)

theorem truncated {cache : CacheRead (σ := σ)} (h : DriverScopeDisk.Scope fs xs)
    (src : Source fs s cache) (format : RequiresHeader τ s.decode)
    (small : ∀ p, s.cache = some p → ∀ b, fs.read p = some b → b.size < 8456) :
    CacheRead.loaded cache = ok none ∧ DriverFreshExits.Guards fs s j1 ∧
    ∀ pool, DriverFreshExits.branch fs s j1 pool = .proceed false := by
  have cold : DriverFreshExits.loaded fs s = false := by
    unfold DriverFreshExits.loaded
    cases e : s.cache with
    | none => rfl
    | some p =>
      change (fs.read p).any s.decode = false
      cases r : fs.read p with
      | none => rfl
      | some b =>
        change s.decode b = false
        apply Bool.eq_false_iff.mpr
        intro yes
        obtain ⟨data,len,_,okHeader⟩ := format b yes
        rw [short data (len.symm ▸ small p e b r)] at okHeader
        simp at okHeader
  exact ⟨entry src cold,guards h cold,DriverFreshExits.proceeds (guards h cold)⟩
end Header

#print axioms fromLoad
#print axioms entry
#print axioms missing
#print axioms truncated
end LinkReference.Equivalence.DriverPollFresh
