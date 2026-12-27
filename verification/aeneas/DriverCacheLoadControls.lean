import DriverCacheLoadEntry
import CacheStageCases
import CacheLookupCases
import DriverPollFreshControls

/-! Real short reads with a willing suffix. The executable boundary
test also feeds the catalog's empty image to the translated decoder
and checks the projected success fields, using the catalog's foreign
instances. The test does not certify post-header validation. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverCacheLoad.Controls
open bald_input_cache_store.bald_input_cache_state
open DriverPollFresh.Controls (disk state)
open DriverFreshExits (argv)
open DriverScopeDisk (overlayReads)

def path := "/cache/out"

def reader (data : Slice Std.U8) (mapOK statOK : Bool) : OS where
  Storage := Unit
  File := Unit
  Mapping := Unit
  Metadata := Unit
  Error := Unit
  openFile p := if p = path then .ok () else .error ()
  mmap _ := if mapOK then .ok () else .error ()
  metadata _ := if statOK then .ok () else .error ()
  identity _ := ⟨1#u64,2#u64,3#u64,4#u64⟩
  view _ := data
  address _ := 42#usize

def template : Option (Record Unit) :=
  CacheLookupCases.cache.bind (fun c => c.configuration.loaded)

def session (row : Option (Record Unit)) : CacheSession (σ := Unit) :=
  { rollback := none, recording := (), configuration := ⟨(),(),row,none,(),(),(),(),false,(),none⟩,
    status := ⟨(),(),(),(),(),(),(),(),(),(),(),()⟩ }

theorem willing : template.isSome = true ∧
    CacheRead.loaded (some (session template)) = ok template := by
  refine ⟨rfl,?_⟩
  exact DriverPollFresh.poll _ (flag := false) (recovery := none) rfl rfl

theorem errors (d : Slice Std.U8) :
    load (τ := Unit) (reader d true true) () "out" (σ := Unit) (fun _ _ _ _ => template) = ok none ∧
    load (τ := Unit) (reader d false true) () path (σ := Unit) (fun _ _ _ _ => template) = ok none ∧
    load (τ := Unit) (reader d true false) () path (σ := Unit) (fun _ _ _ _ => template) = ok none :=
  ⟨rfl,rfl,rfl⟩

theorem changed {d : Slice Std.U8} {fs : CoreLink.Files}
    (different : fs.read path ≠ some (LinkBytes.bytes d.val)) :
    ¬ Stable (reader d true true) fs path :=
  fun h => different (h () rfl () rfl)

def almost : Slice Std.U8 := .from (List.replicate 8455 0#u8) (by rw [List.length_replicate]; scalar_tac)

theorem lastShort (k : DriverUnifiedScope.InputKind) (stale : ByteArray) :
    let fs := disk k (some (LinkBytes.bytes almost.val)) stale stale
    let run := load (τ := Unit) (reader almost true true) () path (σ := Unit) (fun _ _ _ _ => template)
    run = ok none ∧ CacheRead.loaded (some (session none)) = ok none ∧
    DriverFreshExits.Guards fs {state with decode := fun _ => false} DriverRouteEvidence.Witness.j1 := by
  intro fs run
  have stable : Stable (reader almost true true) fs path := fun _ _ _ _ => rfl
  have small : ∀ b, fs.read path = some b → b.size < 8456 := by
    intro b eq
    change some (LinkBytes.bytes almost.val) = some b at eq
    rw [← Option.some.inj eq,LinkBytes.bytes_size,almost,Slice.from_val,List.length_replicate]
    decide
  have miss : run = ok none := truncated stable small
  have scope : DriverScopeDisk.Scope fs argv := ⟨rfl,k,overlayReads _ _⟩
  have result := fresh (path := path) (τ := Unit) (storage := ()) (suffix := fun _ _ _ _ => template)
    (s := state) (cache := some (session none)) scope rfl stable small
    (by intro c eq; cases eq; exact miss) (by intro c eq; cases eq; exact ⟨false,none,rfl,rfl⟩)
  obtain ⟨_,_,rfl,loaded,guards,_⟩ := result
  have empty : (fun b => (atBytes fs path (none : Option (Record Unit)) b).isSome) =
      fun _ => false := by funext b; simp [atBytes]
  rw [empty] at guards
  exact ⟨miss,loaded,guards⟩

/-- No proof depends on execution of this additional smoke test. -/
def boundary : Bool :=
  match CacheStageCases.empty.match with
  | .ok d =>
    let run := fun data => load (τ := Unit) (reader data true true) () path
      (σ := Unit) (fun _ _ _ _ => template)
    match (run d).match,(run (CacheStageCases.edit d 0 0#u8)).match with
    | .ok (some row),.ok none =>
      d.val.length == 8456 && row.entries.val.isEmpty && row.file.inode.val == 3 &&
        row.base.val == 42
    | _,_ => false
  | _ => false

#print axioms willing
#print axioms errors
#print axioms changed
#print axioms lastShort
end LinkReference.Equivalence.DriverCacheLoad.Controls

def main : IO Unit := do
  unless LinkReference.Equivalence.DriverCacheLoad.Controls.boundary do
    throw (IO.userError "expected empty image acceptance and rejection of changed magic")
  IO.println "8456-byte image and changed magic passed"
