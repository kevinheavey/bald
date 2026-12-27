import DriverPollFreshEntry

namespace LinkReference.Equivalence.DriverPollFresh.Controls
open CoreLink (Files)
open DriverUnifiedScope (InputKind)
open DriverScopeDisk (Scope overlay overlayReads)
open DriverFreshExits
open DriverRouteEvidence.Witness (j1)
open Aeneas Aeneas.Std Result bald_input_cache_store bald_input_cache_state

local instance : Foreign Bool :=
  ⟨fun _ => Unit,fun _ _ => Unit,Unit,Unit,Unit,Unit,Unit,Unit,fun _ => Unit,Unit,Unit,Option,
    Unit,Std.U32,Unit,Unit,fun _ => Unit,Unit⟩

local instance : Calls Bool :=
  ⟨fun _ _ => ok false,fun _ _ _ => ok (),fun _ => ok none,fun _ _ => ok false,
    fun _ _ _ => ok none⟩

def session (row : Option (bald_input_cache_format.Loaded (σ := Bool))) :
    CacheSession (σ := Bool) :=
  { rollback := none, recording := (), configuration := ⟨(),(),row,none,(),(),(),(),false,(),none⟩,
    status := ⟨(),(),(),(),(),(),(),(),(),(),(),()⟩ }

def disk (k : InputKind) (file : Option ByteArray) (other stale : ByteArray) : Files :=
  overlay {read := fun p =>
    if p = "/cache/out" then file else if p = "out" then some stale
    else if p = "/cache/unrelated" then some other else some "text".toUTF8} k

def state : DriverFreshExits.State :=
  ⟨some "/cache/out",fun _ => true,true,fun _ => ⟨false,false,true,false,true⟩,[],[],true⟩

theorem surrounding (k : InputKind) (other stale : ByteArray) :
    let fs := disk k none other stale
    Scope fs argv ∧ fs.read "out" = some stale ∧ fs.read "/cache/unrelated" = some other ∧
    fs.read "notes" = some "text".toUTF8 ∧
    CacheRead.loaded (some (session none)) = ok none ∧
    ∀ pool, branch fs state j1 pool = .proceed false := by
  intro fs
  have h : Scope fs argv := ⟨rfl,k,overlayReads _ _⟩
  have src : Source fs state (some (session none)) := by
    constructor
    · rintro c hc
      cases hc
      intro record e
      cases e
    · rintro c hc
      cases hc
      exact ⟨false,none,rfl,rfl⟩
  have absent : Missing fs state.cache := by
    intro p hp b
    cases hp
    exact nofun
  obtain ⟨read,_,pass⟩ := missing h src absent
  exact ⟨h,rfl,rfl,rfl,read,pass⟩

/-- An available record in a non-incremental session is observable.
Assume an accepting decoder and a willing null probe in the guard
model. This does not assert that arbitrary bytes pass Rust validation. -/
theorem warm (k : InputKind) (bytes other stale : ByteArray)
    (row : bald_input_cache_format.Loaded (σ := Bool)) :
    let fs := disk k (some bytes) other stale
    Scope fs argv ∧ ¬ Missing fs state.cache ∧
    Source fs state (some (session (some row))) ∧
    (session (some row)).configuration.incremental = false ∧
    CacheRead.loaded (some (session (some row))) = ok (some row) ∧
    branch fs state j1 .caller = .leave .repair := by
  intro fs
  refine ⟨⟨rfl,k,overlayReads _ _⟩,fun m => m _ rfl bytes rfl,?_,rfl,?_,rfl⟩
  · constructor
    · intro c hc record e
      exact ⟨_,bytes,rfl,rfl,rfl⟩
    · intro c hc
      cases hc
      exact ⟨false,none,rfl,rfl⟩
  · exact poll (session (some row)) (flag := false) (recovery := none) rfl rfl

#print axioms surrounding
#print axioms warm
end LinkReference.Equivalence.DriverPollFresh.Controls
