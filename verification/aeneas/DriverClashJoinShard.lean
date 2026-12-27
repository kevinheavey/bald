import DriverClashJoinReport

/-! Tie the run returned by Drain.run_at to the selected worker. The
same lookup in the same ordered collection fixes its shard, and suffix
cancellation then fixes its entire error vector before enrichment. -/
open Aeneas Aeneas.Std Result bald_resolve_walk
open bald_resolve_walk.bald_resolve_types (Global)
open _root_.bald_resolve_shard_state (ShardOut)
open _root_.bald_resolve_shard_state.bald_args_diagnostics (ResolveError)
open DriverClashesBridge
namespace LinkReference.Equivalence.DriverClashJoin
open DriverProductionDuplicate

variable {σ τ ρ : Type} [bald_resolve_walk.Foreign σ] [reporter_walk.Foreign τ]
  [reporter_walk.Calls τ] [bald_resolve_shard_state.Foreign ρ]

structure Collection (ρ : Type) [bald_resolve_shard_state.Foreign ρ] where
  v : alloc.vec.Vec (ShardOut (σ := ρ))
  empty : Bool
  limit : Nat
  text : DriverDrainExtract.Suffix

def Collection.rows (a : Collection ρ) := Drain.shard_out none a.empty a.limit a.text a.v.val

def Collection.enrich (a : Collection ρ) (k j : Nat) (e : ResolveError) : ResolveError :=
  { e with message := e.message ++ (if a.empty then "" else a.text a.limit k j) }

/-- The winner projection at a reached worker, including the three inputs
to zip. Only the selected worker needs the table and regularity laws. -/
structure Site (σ τ : Type) [bald_resolve_walk.Foreign σ] [reporter_walk.Foreign τ]
    [reporter_walk.Calls τ] (a : Collection ρ) where
  inputs : Inputs (σ := σ)
  N : Type
  G : Type
  S : Type
  numbers : alloc.vec.Vec N
  regions : List G
  sections : List S
  workers : Drain.Item N G S → Worker σ τ ρ
  collected : Drain.Collected (fun x => (workers x).job inputs)
    (Drain.work numbers regions sections) a.v
  q : Drain.Item N G S
  numbered : numbers.val[q.1]? = some q.2.1.1
  region : regions[q.1]? = some q.2.1.2
  section_ : sections[q.1]? = some q.2.2
  matched : Production.view (workers q).start.inputs = Walk.view inputs
  fresh : (workers q).start.errors.val = []
  on : bald_resolve_walk.Contents
  shows : (workers q).T → Nat → Option (Global (σ := σ))
  Inv : (workers q).T → Option Nat → List Place → Prop
  Does : Place → Global (σ := σ) → Global (σ := σ) → Prop
  laws : LawfulFor Does (workers q).inst on shows Inv
  steady : Steady Does inputs on
  regular : Regular inputs on
  few : inputs.files.val.length ≤ 2^32
  strict : inputs.policy.allow_multiple_def = false
  inv : Inv (workers q).t none []
  initial : ∀ n, shows (workers q).t n = none

variable {a : Collection ρ} (s : Site σ τ a)

abbrev Site.worker := s.workers s.q

/-- Retain the actual pushed raw error and the same offset in the returned
shard. No claims about which collision wins if more than two rows clash. -/
def Origin (run : Run s.inputs s.on a.rows) (j : Nat) (e : Raw) : Prop :=
  ∃ out, walk_shard s.worker.inst (Walk.hear (Production.reporter s.worker.start.inputs)
      s.worker.names) s.inputs s.worker.t s.worker.sections s.worker.notes s.worker.start = ok out ∧
    run.vector run.out.2.2.2 = Production.vector out.2.2.2.errors ∧
    out.2.2.2.errors.val[j]? = some e ∧ e.kind = .Duplicate ∧
    Emitted s.worker.start s.worker.names out.2.2.2 j e ∧
    run.shard.errors.val[j]? = some (a.enrich s.q.1 j (Production.error e))

theorem joined {id : Nat} (two : 2 ≤ (strongRows s.inputs s.on id).length) :
    ∃ run : Run s.inputs s.on a.rows, run.index = s.q.1 ∧
      ∃ j e, Origin s run j e := by
  let p := Production.reporter s.worker.start.inputs
  have clash := Walk.clashes p s.inputs s.matched s.worker.names
  have reports := Walk.reports p s.inputs s.matched s.worker.names
  obtain ⟨run, idx, stored⟩ := Drain.run_at a.empty a.limit a.text s.collected
    s.numbered s.region s.section_ s.shows s.Inv s.Does s.laws s.steady s.regular
    s.few s.strict clash s.inv s.initial
  have pos := Drain.work_index s.numbered s.region s.section_
  obtain ⟨out, ran, _⟩ := Drain.collected_at s.collected pos
  obtain ⟨shard, found, kept, _⟩ := Drain.sent a.empty a.limit a.text s.collected pos ran
  have atRun := run.found
  rw [idx] at atRun
  have eq := Option.some.inj (atRun.symm.trans found)
  subst shard
  have vector : run.vector run.out.2.2.2 = Production.vector out.2.2.2.errors :=
    alloc.vec.Vec.ext _ _ (cancel (fun j => if a.empty then "" else a.text a.limit s.q.1 j)
      (stored.symm.trans kept))
  rw [strongRows, List.length_map] at two
  have hit := duplicate s.laws s.steady s.regular reports s.few s.inv s.initial ran s.strict two
  change true ∈ (Production.vector out.2.2.2.errors).val.map isDuplicate at hit
  rw [Production.vector, alloc.vec.Vec.from_val, List.map_map] at hit
  obtain ⟨e,mem,kind⟩ := List.mem_map.mp hit
  have dup : e.kind = .Duplicate := by
    cases h : e.kind <;> simp [Production.error, isDuplicate, h] at kind ⊢
  obtain ⟨j, atError⟩ := List.mem_iff_getElem?.mp mem
  have plain : Plain s.inputs s.on := fun h => by rw [s.regular.gnu] at h; cases h
  obtain ⟨ids,_,trace,_⟩ := walk_exact s.laws s.steady plain s.few s.inv s.initial ran
  have gnu : s.worker.start.inputs.policy.lld_duplicates = false :=
    (congrArg View.lld s.matched).trans s.regular.gnu
  have push := (provenance s.worker.start s.worker.names gnu s.fresh trace).2 j e atError
  refine ⟨run,idx,j,e,out,ran,vector,atError,dup,push,?_⟩
  rw [stored, vector, Production.vector, alloc.vec.Vec.from_val]
  simp [atError, Collection.enrich]

#print axioms joined
end LinkReference.Equivalence.DriverClashJoin
