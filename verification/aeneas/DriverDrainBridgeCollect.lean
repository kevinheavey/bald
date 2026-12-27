import ParLaws
import DriverDrainBridgeRows
import ResolveWalk

/-! From work = numbered.zip(regions).zip(section_regions).enumerate()
to the MIR collect join. Use the catalog's ordered iterator contract for
the serial traversal and its Rayon collect law for arbitrary cuts.
The caller supplies the reached arguments to walk_shard and the unrelated
fields of the worker return. Its errors field is always overwritten. -/
open Aeneas Aeneas.Std Result bald_resolve_walk
open _root_.bald_resolve_shard_state (ShardOut)
open _root_.bald_resolve_shard_state.bald_args_diagnostics (ResolveError)
open DriverDrainExtract (Suffix)
namespace LinkReference.Equivalence.DriverProductionDuplicate.Drain

variable {σ ρ : Type} [bald_resolve_walk.Foreign σ] [bald_resolve_shard_state.Foreign ρ]
  {inputs : Inputs (σ := σ)}

structure Job (inputs : Inputs (σ := σ)) (ρ : Type) [bald_resolve_shard_state.Foreign ρ] where
  T : Type
  R : Type
  inst : Table (σ := σ) T
  hears : Report (σ := σ) R
  vector : R → alloc.vec.Vec ResolveError
  t : T
  sections : Slice Std.U32
  notes : ShardNotes
  r : R
  frame : ShardOut (σ := ρ)

def Job.call (job : Job inputs ρ) : Result (ShardOut (σ := ρ)) := do
  let out ← walk_shard job.inst job.hears inputs job.t job.sections job.notes job.r
  ok { job.frame with errors := job.vector out.2.2.2 }

variable {N G S : Type}

abbrev Item (N G S : Type) := Nat × ((N × G) × S)

def work (numbers : alloc.vec.Vec N) (regions : List G) (sections : List S) :
    alloc.vec.Vec (Item N G S) :=
  .from (((numbers.val.zip regions).zip sections).zipIdx.map Prod.swap) (by
    rw [List.length_map, List.length_zipIdx, List.length_zip, List.length_zip]
    exact le_trans (Nat.min_le_left _ _) (le_trans (Nat.min_le_left _ _) numbers.property))

theorem work_index {numbers : alloc.vec.Vec N} {regions : List G} {sections : List S}
    {i : Nat} {n : N} {g : G} {s : S} (hn : numbers.val[i]? = some n)
    (hg : regions[i]? = some g) (hs : sections[i]? = some s) :
    (work numbers regions sections).val[i]? = some (i, ((n, g), s)) := by
  have pos : ((numbers.val.zip regions).zip sections)[i]? = some ((n,g),s) :=
    List.getElem?_zip_eq_some.mpr ⟨List.getElem?_zip_eq_some.mpr ⟨hn,hg⟩,hs⟩
  simp [work, List.getElem?_zipIdx, pos]

variable {W : Type}

/-- The Rayon map and collect in the catalog's parallel semantics. -/
def parallelCollect (jobs : W → Job inputs ρ) (items : alloc.vec.Vec W) (par : bald_par.Par) :
    Result (alloc.vec.Vec (ShardOut (σ := ρ))) :=
  rayon.iter.ParallelIterator.collect.default
    (rayon.iter.map.Map.Insts.RayonIterParallelIterator
      (rayon.vec.IntoIter.Insts.RayonIterParallelIterator W) (BuiltinFn W (ShardOut (σ := ρ))))
    (alloc.vec.Vec.Insts.RayonIterFromParallelIterator _) ⟨⟨par, items⟩, fun w => (jobs w).call⟩

/-- Successful collect, with the schedule and branch left open. -/
def Collected (jobs : W → Job inputs ρ) (items : alloc.vec.Vec W)
    (v : alloc.vec.Vec (ShardOut (σ := ρ))) : Prop :=
  bald_par.each (fun w => (jobs w).call) items.val = ok v.val ∨
    ∃ par, parallelCollect jobs items par = ok v

/-- Construct the collection from completed walks alone. For fixed job inputs
and frames the same vector works in serial order and for every Rayon cut. -/
theorem collect_of_walks {jobs : W → Job inputs ρ} {items : alloc.vec.Vec W}
    (done : ∀ x ∈ items.val, ∃ out, walk_shard (jobs x).inst (jobs x).hears inputs
      (jobs x).t (jobs x).sections (jobs x).notes (jobs x).r = ok out) :
    ∃ v : alloc.vec.Vec (ShardOut (σ := ρ)),
      bald_par.each (fun w => (jobs w).call) items.val = ok v.val ∧
      ∀ par, parallelCollect jobs items par = ok v := by
  let f := fun x => (jobs x).call
  obtain ⟨ys, serial, pairs⟩ := ParLaws.each_ok f (fun _ _ => True) items.val (by
    intro x hx
    obtain ⟨out, ran⟩ := done x hx
    exact ⟨{ (jobs x).frame with errors := (jobs x).vector out.2.2.2 }, by simp [f, Job.call, ran], trivial⟩)
  have room : ys.length ≤ Usize.max := pairs.length_eq ▸ items.property
  refine ⟨.from ys room, by simpa only [alloc.vec.Vec.from_val] using serial, ?_⟩
  intro par
  obtain ⟨v, ran, eq⟩ := ParLaws.collect_ok
    (ParLaws.gives_map (BuiltinFn W (ShardOut (σ := ρ))) f (ParLaws.gives_vec par items) serial) room
  have same : v = alloc.vec.Vec.from ys room := alloc.vec.Vec.ext _ _ (eq.trans (alloc.vec.Vec.from_val _ _).symm)
  rw [← same]
  exact ran

private theorem bound {α β : Type} {m : Result α} {f : α → Result β} {y : β} (h : (m >>= f) = ok y) :
    ∃ x, m = ok x ∧ f x = ok y := by
  cases m <;> simp_all

private theorem each_at {α β : Type} {f : α → Result β} {xs : List α} {ys : List β} {x : α} {i : Nat}
    (all : bald_par.each f xs = ok ys) (here : xs[i]? = some x) :
    ∃ y, ys[i]? = some y ∧ f x = ok y := by
  induction xs generalizing ys i with
  | nil => simp at here
  | cons a rest ih =>
    rw [bald_par.each] at all
    obtain ⟨b, head, tail⟩ := bound all
    obtain ⟨bs, remaining, eq⟩ := bound tail
    have eq' : b :: bs = ys := by simpa using eq
    subst ys
    cases i with
    | zero =>
      have ax : a = x := by simpa using here
      exact ⟨b, rfl, ax ▸ head⟩
    | succ i => exact ih (i := i) remaining (by simpa using here)

variable {jobs : W → Job inputs ρ} {items : alloc.vec.Vec W}
  {v : alloc.vec.Vec (ShardOut (σ := ρ))} {i : Nat} {x : W}

theorem collected_at (col : Collected jobs items v) (here : items.val[i]? = some x) :
    ∃ out, walk_shard (jobs x).inst (jobs x).hears inputs (jobs x).t (jobs x).sections
        (jobs x).notes (jobs x).r = ok out ∧
      v.val[i]? = some { (jobs x).frame with errors := (jobs x).vector out.2.2.2 } := by
  have all : bald_par.each (fun w => (jobs w).call) items.val = ok v.val := by
    rcases col with serial | ⟨par, parallel⟩
    · exact serial
    · exact ParLaws.collect_map (ParLaws.gives_vec par items) (BuiltinFn W (ShardOut (σ := ρ)))
        (fun w => (jobs w).call) parallel
  obtain ⟨row, atRow, called⟩ := each_at all here
  unfold Job.call at called
  obtain ⟨out, ran, ret⟩ := bound called
  have eq : { (jobs x).frame with errors := (jobs x).vector out.2.2.2 } = row := by simpa using ret
  exact ⟨out, ran, eq.symm ▸ atRow⟩

/-- In particular the reporter output is the one in the caller's reached walk,
even if another worker has equal diagnostics or finished first. -/
theorem sent (empty : Bool) (limit : Nat) (text : Suffix)
    (col : Collected jobs items v) (here : items.val[i]? = some x)
    {out} (ran : walk_shard (jobs x).inst (jobs x).hears inputs (jobs x).t (jobs x).sections
      (jobs x).notes (jobs x).r = ok out) :
    ∃ shard, (shard_out none empty limit text v.val)[i]? = some shard ∧
      shard.errors.val = (((jobs x).vector out.2.2.2).val.mapIdx fun j e =>
        { e with message := e.message ++ (if empty then "" else text limit i j) }) ∧
      kinds shard = publish false (((jobs x).vector out.2.2.2).val.map isDuplicate) := by
  obtain ⟨actual, reached, atRow⟩ := collected_at col here
  have eq : actual = out := by simpa using reached.symm.trans ran
  subst actual
  obtain ⟨shard, found, keep⟩ := identity_at empty limit text atRow
  refine ⟨shard, found, keep, ?_⟩
  unfold kinds
  rw [keep]
  apply List.ext_getElem?
  intro j
  simp [publish, Option.map_map, Function.comp_def, isDuplicate]
  rfl

#print axioms work_index
#print axioms collect_of_walks
#print axioms collected_at
#print axioms sent
end LinkReference.Equivalence.DriverProductionDuplicate.Drain
