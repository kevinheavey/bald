import DriverCacheLoad

/-! Boundary to open_for_output. CacheOpen supplies the resolved path
and the constructor handoff of this call's normal result. The finite
decoder only reports that answer at this snapshot's bytes. It makes no
prediction about running load on other contents. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverCacheLoad
open bald_input_cache_store bald_input_cache_state
open DriverRouteEvidence.Witness (j1)
variable {τ : Type} [bald_input_cache_writer.Foreign τ] [bald_input_cache_writer.Calls τ]
  {σ : Type} [Foreign σ] {io : OS} {storage : io.Storage} {path : String}
  {suffix : Suffix io σ} {answer : Option (Record σ)} {fs : CoreLink.Files}
  {s : DriverFreshExits.State} {xs : List String}

/-- Extend the answer by none outside the observed snapshot. -/
def atBytes (fs : CoreLink.Files) (path : String) (answer : Option (Record σ)) (b : ByteArray) :=
  if fs.read path = some b then answer else none

theorem bind_disk (stable : Stable io fs path)
    (run : load (τ := τ) io storage path suffix = ok answer) :
    (fs.read path).bind (atBytes fs path answer) = answer := by
  cases answer with
  | none => cases e : fs.read path <;> simp [atBytes]
  | some record =>
    obtain ⟨_,_,_,_,_,_,a,b,_⟩ := returned run
    simp [atBytes,stable _ a _ b]

theorem requiresHeader (stable : Stable io fs path)
    (run : load (τ := τ) io storage path suffix = ok answer) :
    DriverPollFresh.RequiresHeader τ (fun b => (atBytes fs path answer b).isSome) := by
  intro bytes yes
  simp only [atBytes] at yes
  split at yes
  · rename_i read
    cases answer with
    | none => contradiction
    | some record =>
      obtain ⟨_,m,_,header,_,_,a,b,_,decoded,_⟩ := returned run
      exact ⟨io.view m,stable.length a b bytes read,header,decoded⟩
  · contradiction

variable [Calls σ] {cache : CacheRead (σ := σ)}

def Observations (cache : CacheRead (σ := σ)) : Prop :=
  ∀ c, cache = some c → ∃ flag recovery,
    core.sync.atomic.AtomicBoolAlign1U8.load c.status.inputs_only .Relaxed = ok flag ∧
    bald_cache_session_config.Configuration.active_recovery c.configuration = ok recovery

/-- No premise about the model decoder, header acceptance, or whether a
record exists. Bind the result to exactly the field before filtering. -/
theorem fromLoad (resolved : s.cache = some path) (stable : Stable io fs path)
    (run : load (τ := τ) io storage path suffix = ok answer)
    (stored : ∀ c, cache = some c → c.configuration.loaded = answer)
    (observe : Observations cache) :
    DriverPollFresh.Source fs {s with decode := fun b => (atBytes fs path answer b).isSome} cache ∧
    DriverPollFresh.RequiresHeader τ (fun b => (atBytes fs path answer b).isSome) := by
  refine ⟨DriverPollFresh.fromLoad fs s _ cache ?_ observe,requiresHeader stable run⟩
  intro c hc
  rw [stored c hc,resolved]
  exact (bind_disk stable run).symm

/-- The cache session can be absent. Otherwise the caller need only
connect its constructor argument to load on the resolved name. -/
theorem unobserved
    (handoff : ∀ c, cache = some c →
      load (τ := τ) io storage path suffix = ok c.configuration.loaded)
    (observe : Observations cache)
    (miss : load (τ := τ) io storage path suffix = ok none) :
    CacheRead.loaded cache = ok none := by
  cases cache with
  | none => simp [CacheRead.loaded,core.option.Option.filter,core.option.Option.and_then]
  | some c =>
    obtain ⟨flag,recovery,a,b⟩ := observe c rfl
    rw [DriverPollFresh.poll c a b,ParseRun.same ((handoff c rfl).symm.trans miss)]
    simp

theorem mapFailed {f e} (opened : io.openFile path = .ok f) (failed : io.mmap f = .error e)
    (handoff : ∀ c, cache = some c →
      load (τ := τ) io storage path suffix = ok c.configuration.loaded)
    (observe : Observations cache) :
    CacheRead.loaded cache = ok none :=
  unobserved handoff observe (map_error opened failed)

/-- Missing snapshot bytes imply no observation for the original
state, independently of its decoder. -/
theorem absent (scope : DriverScopeDisk.Scope fs xs)
    (resolved : s.cache = some path) (stable : Stable io fs path)
    (unreadable : fs.read path = none)
    (handoff : ∀ c, cache = some c →
      load (τ := τ) io storage path suffix = ok c.configuration.loaded)
    (observe : Observations cache) :
    CacheRead.loaded cache = ok none ∧ DriverFreshExits.Guards fs s j1 ∧
    ∀ pool, DriverFreshExits.branch fs s j1 pool = .proceed false := by
  have miss := missing (τ := τ) (storage := storage) (suffix := suffix) stable unreadable
  have cold : DriverFreshExits.loaded fs s = false := by
    simp [DriverFreshExits.loaded,resolved,unreadable]
  have guards := DriverPollFresh.guards scope cold
  exact ⟨unobserved handoff observe miss,guards,DriverFreshExits.proceeds guards⟩

theorem fresh (scope : DriverScopeDisk.Scope fs xs)
    (resolved : s.cache = some path) (stable : Stable io fs path)
    (small : ∀ b, fs.read path = some b → b.size < 8456)
    (handoff : ∀ c, cache = some c →
      load (τ := τ) io storage path suffix = ok c.configuration.loaded)
    (observe : Observations cache) :
    ∃ row, load (τ := τ) io storage path suffix = ok row ∧ row = none ∧
      let actual := {s with decode := fun b => (atBytes fs path row b).isSome}
      CacheRead.loaded cache = ok none ∧ DriverFreshExits.Guards fs actual j1 ∧
      ∀ pool, DriverFreshExits.branch fs actual j1 pool = .proceed false := by
  have miss := truncated (τ := τ) (storage := storage) (suffix := suffix) stable small
  have stored := fun c hc => ParseRun.same ((handoff c hc).symm.trans miss)
  obtain ⟨src,format⟩ := fromLoad resolved stable miss stored observe
  have h := DriverPollFresh.truncated scope src format (by
    intro p e
    change s.cache = some p at e
    cases Option.some.inj (resolved.symm.trans e)
    exact small)
  exact ⟨none,miss,rfl,h⟩

#print axioms bind_disk
#print axioms requiresHeader
#print axioms fromLoad
#print axioms unobserved
#print axioms mapFailed
#print axioms absent
#print axioms fresh
end LinkReference.Equivalence.DriverCacheLoad
