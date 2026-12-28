import DriverCommonBridgeRows
import DriverBinderResultFinish
import DriverDiagClosedGate

/-! The sixteen successful walks, in collector order. Each worker
supplies the other ShardOut operands and the other ShardNotes fields.
Neither of their placeholder bits is read. The caller of merge_mid
supplies the same gather used for the undefined indices. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverCommonBridge
open bald_undefined_diagnose DriverBinderResult DriverProductionRefusal DriverDiagClosed
open bald_resolve_walk (Inputs Table Report ShardNotes walk_shard)
open bald_resolve_walk.DriverBinderResult (walk_numbered)
open bald_resolve_shard_state (ShardOut ShardLists)
open DriverProductionEligibility (ShardTable)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {ρ β δ α T R : Type} [bald_resolve_walk.Foreign ρ]
  [bald_resolve_shard_state.Foreign β] [bald_undefined_diagnose.Foreign δ] [SharedTypes.Foreign α]

/-- Per-region operands of the already successful walk. The initial
boolean is Default<bool> from freshMoves. The table and report state,
the range of ids and the result of the walk are specific to the region. -/
structure Region (tab : Table (σ := ρ) T) (log : Report (σ := ρ) R)
    (src : Inputs (σ := ρ)) (β : Type) [bald_resolve_shard_state.Foreign β] where
  table : T
  ids : Slice Std.U32
  notes : ShardNotes
  reports : R
  other : ShardOut (σ := β)
  result : T × Slice Std.U32 × ShardNotes × R
  ran : walk_shard tab log src table ids {notes with saw_common := false} reports = ok result

variable {tab : Table (σ := ρ) T} {log : Report (σ := ρ) R} {src : Inputs (σ := ρ)}

def Region.output (w : Region tab log src β) :=
  {w.other with saw_common := w.result.2.2.1.saw_common}

theorem Region.call (w : Region tab log src β) :
    shard tab log src w.table w.ids w.notes w.reports w.other = ok w.output := by
  simp only [shard,start,core.default.DefaultBool.default,bind_ok,w.ran]
  cases w with
  | mk _ _ _ _ _ result _ => cases result; rfl

def collect (ws : Fin 16 → Region tab log src β) : Mid β :=
  alloc.vec.Vec.from (List.ofFn fun i => (ws i).output) (by simp; scalar_tac)

theorem provenance (ws : Fin 16 → Region tab log src β) :
    Walked tab log src (collect ws) := by
  intro x mem
  change x ∈ List.ofFn (fun i => (ws i).output) at mem
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
  exact ⟨_,_,_,_,_,(ws i).call⟩

variable {on : bald_resolve_walk.Contents} {us : List (BaldStage.Parsed α)}
  {m : BaldStage.Match} {infos : Nat → Relr.Elf.Objects.FileInfo}
  (same : bald_resolve_walk.Together src on us m pair [] infos infos)
  (ws : Fin 16 → Region tab log src β)

include same in
theorem flags : ∀ sh ∈ (collect ws).val, sh.saw_common = false := by
  intro sh mem
  change sh ∈ List.ofFn (fun i => (ws i).output) at mem
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
  exact walk_numbered (numbered same tab) (ws i).ran

/-- Copy the bit into the Resolution constructor. Other fields come
from the numeric and tag projection checked at the diagnosis boundary.
The old bit of the template is immaterial, even when set. -/
def assembled (j : Job δ) (l : ShardLists) : Job δ :=
  {j with res := {j.res with has_common := l.has_common}}

theorem independent (j : Job δ) (l : ShardLists) (b : Bool) :
    assembled {j with res := {j.res with has_common := b}} l = assembled j l := by rfl

variable {j : Job δ} {l : ShardLists} {first : Nat} {tables : List (ShardTable β)}
  (ids : Gathered j first tables (alloc.vec.Vec.deref (collect ws)) l)

/- A nonconstant computation of the other operands need only agree at
this call site. In particular its placeholder bit need not be clear. -/
include ids in
theorem atCall (symbols : Symbols)
    (fields : Mid β → Slice DriverBinderResult.Symbol → ShardLists → Result (bald_undefined_diagnose.bald_resolve_types.Resolution (σ := δ)))
    (stale : Bool)
    (operands : fields (collect ws) (alloc.vec.Vec.deref symbols) l =
      ok {j.res with has_common := stale}) :
    finish fields (collect ws) (alloc.vec.Vec.deref symbols) =
      ok (.Ok (assembled j l).res) := by
  simp only [finish,ids.gather,bind_ok,operands]
  rfl

include ids in
theorem constructed (symbols : Symbols) :
    finish (fun _ _ _ => ok j.res) (collect ws) (alloc.vec.Vec.deref symbols) =
      ok (.Ok (assembled j l).res) := by
  exact atCall ws ids symbols _ j.res.has_common rfl

include same ids in
theorem boundClear (symbols : Symbols) :
    (assembled j l).res.has_common = false :=
  noCommon (numbered same tab) (provenance ws) (constructed ws ids symbols)

#print axioms Region.call
#print axioms provenance
#print axioms flags
#print axioms independent
#print axioms atCall
#print axioms constructed
#print axioms boundClear
end LinkReference.Equivalence.DriverCommonBridge
