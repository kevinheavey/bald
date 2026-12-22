import LinkMutationRoute
import LinkPatchMixedProofs

/-! Interpret the two commit loops on the actual operation tags.
The worker pass must leave the whole mapping intact if even one
operation is Gaps. The serial pass then copies every selected slice,
including windows that would have been eligible on their own. -/
namespace LinkPatch.Mutation.Batch
open Aeneas Aeneas.Std Result Relr Relr.Store Relr.Elf Partition

def tag (op : Mixed.Operation) : Driver.Operation :=
  match op.gaps with
  | none => .window op.copy (finish op.copy)
  | some _ => .gaps

def submit (ops : List Mixed.Operation) := ops.map tag

def used (here : Bool) (k : Nat) (ops : List Mixed.Operation) :=
  Mixed.pureWindows ops && eligible here k true (Mixed.sections ops)

def one (handled : Bool) (op : Mixed.Operation) : Option (List Write × Ranges) := do
  let full := (op.copy.base,finish op.copy)
  match op.gaps with
  | none =>
    let ws ← if handled then some [] else Extracted.project op.copy
    return (ws,[full,full])
  | some gs =>
    return (gs,gs.map (fun w => (w.offset,stop w)) ++ [full,full])

def serial (handled : Bool) (ops : List Mixed.Operation) : Option (List Write × Ranges) := do
  Commit.ready Commit.commit Commit.fill
  let batches ← ops.mapM (one handled)
  return (batches.flatMap Prod.fst,batches.flatMap Prod.snd)

abbrev Writes := @Execution Mixed.Operation submit serial

abbrev Run (s : Route.Services) (here : Bool) (threads : Nat) (ops : List Mixed.Operation)
    (sort : List Copy → List Copy) (old : Field.Buffer) :=
  Route.Path s ops (Writes here threads ops sort old)

variable {n : Nat} {ops : List Mixed.Operation} {old out : ByteArray}
    {sort : List Copy → List Copy} {here : Bool} {k : Nat}

theorem uniform (pure : Mixed.pureWindows ops) :
    submit ops = Launch.program (Mixed.sections ops) ∧
    Mixed.writes ops = (Mixed.sections ops).flatMap Copy.writes ∧
    Mixed.dirty ops = Mutation.dirty (Mixed.sections ops) := by
  induction ops with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons op ops ih =>
    simp only [Mixed.pureWindows,List.all_cons,Bool.and_eq_true,Option.isNone_iff_eq_none] at pure
    obtain ⟨a,b,c⟩ := ih pure.2
    simp only [submit,Launch.program,Mixed.sections,List.map_cons,tag,pure.1,
      Mixed.writes,Mixed.dirty,List.flatMap_cons,Mixed.Operation.writes,Mixed.Operation.dirty,
      Mutation.dirty,Settlement.dirty,Option.getD_none,List.map_nil,List.nil_append] at a b c ⊢
    exact ⟨congrArg (_ :: ·) a,congrArg (_ ++ ·) b,congrArg (_ ++ ·) c⟩

theorem blocked (mixed : Mixed.pureWindows ops = false) :
    Driver.collect n (submit ops) = none := by
  induction ops with
  | nil => contradiction
  | cons op ops ih =>
    simp only [submit,List.map_cons,Driver.collect,List.mapM_cons,tag] at ih ⊢
    cases h : op.gaps with
    | some gs => rfl
    | none =>
      have tail : Mixed.pureWindows ops = false := by
        simpa [Mixed.pureWindows,h] using mixed
      simp [ih tail]

theorem loop (safe : Parallel.prepare n (Mixed.sections ops))
    (handled : Bool) (all : handled → Mixed.pureWindows ops) :
    serial handled ops =
      some (if handled then [] else Mixed.writes ops,Mixed.dirty ops) := by
  have checks := (Parallel.checked safe).1
  clear safe
  unfold serial
  rw [Commit.decoded]
  simp only [Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  induction ops with
  | nil => cases handled <;> rfl
  | cons op ops ih =>
    have first : valid op.copy.input.length 0 op.copy.windows :=
      (checks op.copy List.mem_cons_self).2.1
    have tail := ih (fun h => (Bool.and_eq_true _ _ |>.mp (all h)).2)
      (fun b mem => checks b (List.mem_cons_of_mem _ mem))
    cases rest : ops.mapM (one handled) with
    | none => rw [rest] at tail; contradiction
    | some rows =>
      rw [rest] at tail
      obtain ⟨left,right⟩ := Prod.mk.inj (Option.some.inj tail)
      rw [List.mapM_cons,rest]
      cases h : op.gaps with
      | none =>
        cases handled <;>
          simp [one,h,Extracted.projected _ first,Mixed.writes,Mixed.dirty,Mixed.Operation.writes,
            Mixed.Operation.dirty,left,right] at left right ⊢
      | some gs =>
        have no : handled = false := by
          cases handled
          · rfl
          · have := all rfl
            simp [Mixed.pureWindows,h] at this
        subst handled
        simp [one,h,stop,Mixed.writes,Mixed.dirty,Mixed.Operation.writes,
          Mixed.Operation.dirty,left,right] at left right ⊢


theorem execute (host : old.size ≤ Std.Usize.max)
    (room : ops.length * 2 + 1 ≤ Std.Usize.max)
    (safe : Parallel.prepare old.size (Mixed.sections ops))
    (order : Ordered (sort (Mixed.sections ops)) (Mixed.sections ops))
    (fits : LinkDelta.Fits old.size (Mixed.writes ops))
    (wrote : ByteStore.batch old (Mixed.writes ops) = some out)
    (here : Bool) (k : Nat) :
    ∃ small, Writes here k ops sort (Field.buffer old host) (used here k ops)
      (Field.buffer out small) (Mixed.dirty ops) := by
  cases h : Mixed.pureWindows ops with
  | true =>
    obtain ⟨submitted,writes,dirty⟩ := uniform h
    rw [writes] at wrote
    have cap : (Mixed.sections ops).length * 2 + 1 ≤ Std.Usize.max := by
      simpa only [Mixed.sections,List.length_map] using room
    obtain ⟨small,_,mid,ws,called,fallback,steps⟩ := Mutation.execute host cap safe order wrote here k
    refine ⟨small,room,mid,ws,?_,?_,steps⟩
    · simpa only [submitted,used,h,Bool.true_and] using called
    · rw [loop safe _ (fun _ => h),writes,dirty,used,h,Bool.true_and]
      rw [Mutation.loop safe] at fallback
      exact fallback
  | false =>
    obtain ⟨small,steps⟩ := Field.execute wrote (fun w m => (fits w m).1) host
    have off : used here k ops = false := by simp [used,h]
    rw [off]
    exact ⟨small,room,_,_,Driver.refuse (blocked h),loop safe false (by simp),steps⟩

theorem effect {before now hashed p}
    (capacity : old.size * 2 + 1 ≤ Std.Usize.max)
    (made : Predict.predict old before now hashed = .ok p)
    (perm : ops.Perm (Mixed.forecast old p))
    (order : Ordered (sort (Mixed.sections ops)) (Mixed.sections ops))
    (work : ops ≠ []) (s : Route.Services) (here : Bool) (k : Nat) :
    ∃ host small, ∀ final,
      Run s here k ops sort (Field.buffer old host) final ↔
        final = Route.result s (used here k ops) (Field.buffer p.out small) (Mixed.dirty ops) := by
  obtain ⟨safe,_,fits,wrote,_⟩ := Mixed.scheduled made perm
  have n := (Mixed.capacity made perm).1
  have host : old.size ≤ Std.Usize.max := by omega
  obtain ⟨small,writes⟩ := execute host (by omega) safe order fits wrote here k
  have run := Route.Path.execute s work writes
  exact ⟨host,small,fun _ => ⟨fun other => Route.Path.deterministic other run,fun eq => eq ▸ run⟩⟩

end LinkPatch.Mutation.Batch
#print axioms LinkPatch.Mutation.Batch.execute
#print axioms LinkPatch.Mutation.Batch.effect
