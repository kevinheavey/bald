import DriverGuardBound

/-! Projection of the ELF recorder handed to finish-resolution. Keep the
incremental bit passed to open_for_output separate from the later layout
decision. A cache miss is not a missing session. As in DriverGuardBound,
the direct command has no environment override. -/
namespace LinkReference.Equivalence.DriverProductionGuards
open CoreLink (Files)
open DriverGnuDomain DriverGuardBound
open DriverFreshExits (incremental request)

namespace Cache

/-- These are observations, not premises of success. A path has already
been resolved in State.cache. Binding the namespace may still fail.
The two opens can have different results. prefer's remaining tests include
the compact side proof and broad-edit policy. -/
structure Policy where
  resting : Bool
  namespaceOK : Bool
  amended : Bool
  rebound : Bool
  preferSide : Bool
  first : Bool
  uncached : Bool
  firstRecords : Bool
  coldRoute : Bool
  smallLoaded : Bool

/-- bald-native-runtime before Strategy::begin. Resting can only turn off
patch room. ELF's interface retry uses the same bit on both opens. -/
def initial (s : DriverFreshExits.State) (j : Command.Job) (args : List String) (p : Policy) :=
  incremental j (request args) s.eligible && !(p.resting && !j.finish.relocatable)

def layout (on : Bool) (p : Policy) := on && !(p.first || p.uncached)

/-- bald-dso-interface-relink calls bald-input-cache-state::open_for_output.
Only the configuration.incremental projection of a session is needed. The
side-file session has true hardwired in relink-null::select, but that
function requires the original request and a loaded primary. -/
def session (path : Option String) (loaded on relocatable : Bool) (p : Policy) : Option Bool :=
  if path.isSome && p.namespaceOK && (!(loaded && p.amended) || p.rebound) then
    if loaded && on && p.preferSide then some true else some (on && !relocatable)
  else none

/-- Strategy::handles. Capture of placements also calls inputs_only.
CacheHandles::recorder, InputContext::cache_recorder and CacheRecorder::read
copy the same option. The Bool here records the request for inputs_only. -/
def handles (primary : Option Bool) (loaded : Bool) (p : Policy) : Option Bool × Bool :=
  if p.first then
    if p.firstRecords then (primary,true) else (none,false)
  else if p.coldRoute then
    if loaded && p.smallLoaded then (primary,true) else (none,false)
  else (primary,false)

/-- At resolution::run bb0-2, InputContext::cache_recorder (field 14)
and CacheRecorder::read pass the session to incremental_enabled.
Its closure tests Configuration field 8 before CacheRead::is_enabled observes the relaxed inputs_only load.
Quantify over even an arbitrary observation of that bit at resolution. -/
def record (recorder : Option Bool) (inputsOnly : Bool) :=
  recorder.any fun configured => configured && !inputsOnly

theorem record_iff (r : Option Bool) (only : Bool) :
    record r only = true ↔ r = some true ∧ only = false := by
  cases r with
  | none => simp [record]
  | some b => cases b <;> cases only <;> decide

def recorder (fs : Files) (s : DriverFreshExits.State) (j : Command.Job)
    (args : List String) (p : Policy) :=
  let loaded := DriverFreshExits.loaded fs s
  handles (session s.cache loaded (initial s j args p) j.finish.relocatable p) loaded p

theorem no_new_bit (path : Option String) (loaded rel : Bool) (p : Policy) :
    let primary := session path loaded false rel p
    primary ≠ some true ∧ (handles primary loaded p).1 ≠ some true := by
  have off : session path loaded false rel p ≠ some true := by
    unfold session
    split <;> simp
  refine ⟨off,?_⟩
  unfold handles
  split
  · split <;> simp [off]
  · split
    · split <;> simp [off]
    · exact off

/-- No cold-disk hypothesis is needed for the record bit. In particular
the handles policy can neither create an incremental session nor change
its configuration when inputs and placements are requested. -/
theorem disabled {fs : Files} {ps : List String} (h : Domain fs (argv true ps))
    (s : DriverFreshExits.State) (p : Policy) (only : Bool) :
    let on := initial s (command ps) (argv true ps) p
    let r := recorder fs s (command ps) (argv true ps) p
    on = false ∧ layout on p = false ∧ r.1 ≠ some true ∧ record r.1 only = false := by
  have off : initial s (command ps) (argv true ps) p = false := by
    rw [initial,DriverGuardBound.disabled h s]; rfl
  have no : (recorder fs s (command ps) (argv true ps) p).1 ≠ some true := by
    unfold recorder
    rw [off]
    exact (no_new_bit _ _ _ _).2
  exact ⟨off,by rw [off]; rfl,no,Bool.eq_false_iff.mpr (fun yes => no ((record_iff _ _).mp yes).1)⟩

/-- A cold read can still allocate the primary. Neither the amendment
retry nor preference for a side file is then reached. -/
theorem cold_session {fs : Files} {s : DriverFreshExits.State}
    (miss : s.cache.bind fs.read = none) (on rel : Bool) (p : Policy) :
    session s.cache (DriverFreshExits.loaded fs s) on rel p =
      if s.cache.isSome && p.namespaceOK then some (on && !rel) else none := by
  unfold DriverFreshExits.loaded
  rw [miss]
  simp [session]

/-- The session flag is fixed before deferral. These controls separate
a loaded-cache miss from a missing session, and a disabled layout from
a disabled recorder. The last pair exhibits the inputs-only path. -/
theorem controls (path : String) (p : Policy) :
    let q := {p with namespaceOK := true, first := true, firstRecords := true}
    session (some path) false false false q = some false ∧
    session none false true false q = none ∧
    session (some path) false true false q = some true ∧
    layout true q = false ∧
    handles (some true) false q = (some true,true) ∧
    record (some true) false = true ∧ record (some true) true = false :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms controls
#print axioms record_iff
#print axioms no_new_bit
#print axioms disabled
#print axioms cold_session
end Cache
end LinkReference.Equivalence.DriverProductionGuards
