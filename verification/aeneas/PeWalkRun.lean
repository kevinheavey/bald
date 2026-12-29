import PeWalkExpand
import Mathlib.Tactic.Choose

/-! **The workers of a scope mark all that their work leads to.** Each worker is the translated `visit` with the translated `expand`. What it
hears from the marks is arbitrary, apart from what `Scope` says: a mark is found set only if some worker set it, or if it was set before.

That a scope runs every job that it is given to the end, and that `set` tells one worker alone that a mark is new, is what rayon and an atomic
swap do. The translation doesn't show it. -/
open Aeneas Aeneas.Std Result bald_pe_section_gc PeWalkStep PeWalkExpand
open PartialLoop (bound)
namespace PeWalkRun
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

/-- What the walk reads: the graph, and by section and object what `take` passes on. -/
structure Setting (σ : Type) [Foreign σ] (I : Type) where
  graph : walk.Graph (σ := σ)
  iterator : core.iter.traits.iterator.Iterator I Std.Usize
  /-- The symbols of a section's relocations. -/
  referred : Ref → I
  indices : Ref → List Std.Usize
  /-- An object's associated sections. -/
  rows : Std.Usize → Slice (Std.U32 × Std.U32)
  leads : Key → Option Ref

structure Setting.Good {I : Type} (g : Setting σ I) : Prop where
  names : Leads g.graph g.leads
  yields : ∀ n, Yields g.iterator (g.referred n) (g.indices n)
  sorted : ∀ o, Sorted (g.rows o).val

/-- What a section leads to. -/
def Setting.edges {I : Type} (g : Setting σ I) (n : Ref) : PeWalkMarks.Edge Ref Key → Prop :=
  Lead g.graph (object n) (number n) (g.indices n) (g.rows (object n)).val

variable {I S : Type} {g : Setting σ I} {marks : Std.Usize → walk.Marks S} {log : S → Asked} {notes : S → List (Std.Usize × Std.Usize)}

/-- `Spawner`: it expands with the marks as the section's object sees them. An error ends the walk. -/
def worker (g : Setting σ I) (marks : Std.Usize → walk.Marks S) : walk.Worker (S × List (List Ref)) where
  expand t n stack := do
    let (r, s, stack) ← walk.Graph.expand g.iterator (marks (object n)) g.graph n (g.referred n) (g.rows (object n)) t.1 stack
    match r with
    | .Ok _ => ok ((s, t.2), stack)
    | .Err _ => fail .panic
  spawn t work := ok (t.1, t.2 ++ [work.val])

abbrev Turn := PeWalkMarks.Turn Ref Key

/-- What a worker has done: its turns are all in its record, and what they queued is done, left to others or still owed. -/
structure Doing (g : Setting σ I) (log : S → Asked) (notes : S → List (Std.Usize × Std.Usize)) (first : S) (work : List Ref) (t : S × List (List Ref)) (todo : List Ref)
    (turns : List Turn) : Prop where
  log : log t.1 = log first ++ turns.flatMap (·.asked)
  right : ∀ u ∈ turns, u.Right g.edges g.leads
  noted : ∀ u ∈ turns, ∀ i ∈ g.indices u.node, (object u.node, i) ∈ notes t.1
  more : ∀ p ∈ notes first, p ∈ notes t.1
  taken : ∀ n, n ∈ work ∨ (∃ u ∈ turns, n ∈ u.queued) → (∃ u ∈ turns, u.node = n) ∨ (∃ b ∈ t.2, n ∈ b) ∨ n ∈ todo

theorem visit_does (good : g.Good) (l : ∀ o, Logged (marks o) o log notes) {first last : S} {work : alloc.vec.Vec Ref}
    {given : List (List Ref)} (run : walk.visit (worker g marks) (first, []) work = ok (last, given)) :
    ∃ turns, Doing g log notes first work.val (last, given) [] turns := by
  refine PeWalkVisit.visit_exact (Owes := fun t todo => ∃ turns, Doing g log notes first work.val t todo turns) ⟨?_, ?_⟩
    ⟨[], by simp, by simp, by simp, fun _ h => h, fun n h => by simpa using h⟩ run
  · rintro ⟨s, b⟩ n stack ⟨s', b'⟩ stack' ⟨turns, d⟩ step
    simp only [worker] at step
    obtain ⟨⟨r, s1, st⟩, expanded, step⟩ := bound step
    cases r with
    | Err => simp at step
    | Ok u =>
      cases ok_injective step
      obtain ⟨asked, h, h', did, nodes, keys⟩ := expand_exact (l (object n)) good.names (good.yields n) (good.sorted _) expanded
      have own : ∀ m, m ∈ fresh asked ↔ (.node m, true) ∈ asked := by
        intro m
        simp only [fresh, List.mem_filterMap]
        constructor
        · rintro ⟨x, mem, e⟩
          split at e
          · cases e; exact mem
          · cases e
        · exact fun mem => ⟨_, mem, rfl⟩
      let u : Turn := ⟨n, asked, fresh asked⟩
      have right : u.Right g.edges g.leads := ⟨nodes, keys, did.follows, fun m mem => (own m).mpr mem⟩
      refine ⟨turns ++ [u], by simp [h, d.log, u], fun v mem => ?_, fun v mem i hi => ?_, fun p hp => ?_, fun m hm => ?_⟩
      · rcases List.mem_append.mp mem with mem | mem
        · exact d.right v mem
        · rw [List.mem_singleton.mp mem]; exact right
      · rw [show notes (s', b).1 = _ from h']
        rcases List.mem_append.mp mem with mem | mem
        · exact List.mem_append_left _ (d.noted v mem i hi)
        · rw [List.mem_singleton.mp mem] at hi ⊢
          exact List.mem_append_right _ (List.mem_map_of_mem hi)
      · rw [show notes (s', b).1 = _ from h']
        exact List.mem_append_left _ (d.more p hp)
      · have queue : m ∈ fresh asked → m ∈ stack'.val := fun h => by rw [did.stack]; exact List.mem_append_right _ h
        have old : m ∈ work.val ∨ (∃ u ∈ turns, m ∈ u.queued) → (∃ v ∈ turns ++ [u], v.node = m) ∨ (∃ c ∈ b, m ∈ c) ∨ m ∈ stack'.val := by
          intro h
          rcases d.taken m h with ⟨v, hv, h⟩ | h | h
          · exact .inl ⟨v, List.mem_append_left _ hv, h⟩
          · exact .inr (.inl h)
          · rcases List.mem_append.mp h with h | h
            · exact .inr (.inr (by rw [did.stack]; exact List.mem_append_left _ h))
            · exact .inl ⟨u, by simp, (List.mem_singleton.mp h).symm⟩
        rcases hm with hm | ⟨v, hv, hm⟩
        · exact old (.inl hm)
        · rcases List.mem_append.mp hv with hv | hv
          · exact old (.inr ⟨v, hv, hm⟩)
          · rw [List.mem_singleton.mp hv] at hm
            exact .inr (.inr (queue hm))
  · rintro ⟨s, b⟩ w rest ⟨s', b'⟩ ⟨turns, d⟩ step
    cases ok_injective step
    refine ⟨turns, d.log, d.right, d.noted, d.more, fun n h => ?_⟩
    rcases d.taken n h with h | ⟨c, hc, h⟩ | h
    · exact .inl h
    · exact .inr (.inl ⟨c, List.mem_append_left _ hc, h⟩)
    · rcases List.mem_append.mp h with h | h
      · exact .inr (.inl ⟨w.val, by simp, h⟩)
      · exact .inr (.inr h)

/-- One job of the scope, as it ran: the sections that it was given, and those that it left to others. -/
structure Job (S : Type) where
  first : S
  work : alloc.vec.Vec Ref
  last : S
  given : List (List Ref)

/-- **All jobs of a scope**, which began with the sections of `start`, each marked. -/
structure Scope (g : Setting σ I) (marks : Std.Usize → walk.Marks S) (log : S → Asked) (start : List Ref) (jobs : List (Job S)) : Prop where
  ran : ∀ j ∈ jobs, walk.visit (worker g marks) (j.first, []) j.work = ok (j.last, j.given)
  started : ∀ n ∈ start, ∃ j ∈ jobs, n ∈ j.work.val
  /-- What a worker leaves to others is a job that starts later. The jobs are in the order in which they start. -/
  spawned : ∀ (i : Nat) j, jobs[i]? = some j → ∀ b ∈ j.given, ∃ (i' : Nat) (k : Job S), i < i' ∧ jobs[i']? = some k ∧ k.work.val = b
  /-- What each worker asked. Whoever hears that a mark is set can rely on it: a worker of the scope set it, or it was set before. -/
  asked : ∀ j ∈ jobs, ∃ new, log j.last = log j.first ++ new ∧ ∀ m, (m, false) ∈ new →
    (∃ k ∈ jobs, ∃ more, log k.last = log k.first ++ more ∧ (m, true) ∈ more) ∨ ∃ n ∈ start, m = .node n

/-- A worker of the scope was the first to reach the section, or it was marked before. -/
def Reached (log : S → Asked) (start : List Ref) (jobs : List (Job S)) (n : Ref) : Prop :=
  n ∈ start ∨ ∃ j ∈ jobs, ∃ new, log j.last = log j.first ++ new ∧ (.node n, true) ∈ new

/-- **The marks are closed when the scope ends**, and what each marked section refers to is noted. -/
theorem scope_exact (good : g.Good) (l : ∀ o, Logged (marks o) o log notes) {start : List Ref} {jobs : List (Job S)}
    (scope : Scope g marks log start jobs) {n : Ref} (h : Reached log start jobs n) :
    (∀ m, g.edges n (.node m) → Reached log start jobs m) ∧
      (∀ k, g.edges n (.name k) → ∀ m, g.leads k = some m → Reached log start jobs m) ∧
      ∃ j ∈ jobs, ∀ i ∈ g.indices n, (object n, i) ∈ notes j.last := by
  have each : ∀ j ∈ jobs, ∃ turns, Doing g log notes j.first j.work.val (j.last, j.given) [] turns := fun j mem => visit_does good l (scope.ran j mem)
  choose! turns does using each
  have same : ∀ j ∈ jobs, ∀ new, log j.last = log j.first ++ new → new = (turns j).flatMap (·.asked) :=
    fun j mem new h => List.append_cancel_left (h.symm.trans (does j mem).log)
  have reached : ∀ m, Reached log start jobs m ↔ PeWalkMarks.Marked start (jobs.flatMap turns) m := by
    intro m
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨j, mem, new, h, asked⟩
      rw [same j mem new h] at asked
      obtain ⟨u, hu, h⟩ := List.mem_flatMap.mp asked
      exact ⟨u, List.mem_flatMap.mpr ⟨j, mem, hu⟩, h⟩
    · rintro ⟨u, hu, h⟩
      obtain ⟨j, mem, hu⟩ := List.mem_flatMap.mp hu
      exact ⟨j, mem, _, (does j mem).log, List.mem_flatMap.mpr ⟨u, hu, h⟩⟩
  -- Whatever some job is given has its turn there, or in the job that this one leaves it to.
  have turn : ∀ (left i : Nat) (j : Job S) (m : Ref), jobs.length ≤ i+left → jobs[i]? = some j → m ∈ j.work.val ∨ (∃ u ∈ turns j, m ∈ u.queued) →
      ∃ u ∈ jobs.flatMap turns, u.node = m := by
    intro left
    induction left with
    | zero =>
      intro i j m far at_
      obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp at_
      omega
    | succ left ih =>
      intro i j m far at_ h
      have mem := List.mem_of_getElem? at_
      rcases (does j mem).taken m h with ⟨u, hu, h⟩ | ⟨b, hb, h⟩ | h
      · exact ⟨u, List.mem_flatMap.mpr ⟨j, mem, hu⟩, h⟩
      · obtain ⟨i', k, later, at', same⟩ := scope.spawned i j at_ b hb
        exact ih i' k m (by omega) at' (.inl (same ▸ h))
      · cases h
  have turn : ∀ j ∈ jobs, ∀ m, m ∈ j.work.val ∨ (∃ u ∈ turns j, m ∈ u.queued) → ∃ u ∈ jobs.flatMap turns, u.node = m := by
    intro j mem m h
    obtain ⟨i, at_⟩ := List.getElem?_of_mem mem
    exact turn jobs.length i j m (by omega) at_ h
  have work : PeWalkMarks.Work g.edges g.leads start (jobs.flatMap turns) := by
    refine ⟨fun u hu => ?_, fun m hm => ?_, fun u hu m hm => ?_, fun u hu m hm => ?_⟩
    · obtain ⟨j, mem, hu⟩ := List.mem_flatMap.mp hu
      exact (does j mem).right u hu
    · obtain ⟨j, mem, h⟩ := scope.started m hm
      exact turn j mem m (.inl h)
    · obtain ⟨j, mem, hu⟩ := List.mem_flatMap.mp hu
      exact turn j mem m (.inr ⟨u, hu, hm⟩)
    · obtain ⟨j, mem, hu⟩ := List.mem_flatMap.mp hu
      obtain ⟨new, h, honest⟩ := scope.asked j mem
      rw [same j mem new h] at honest
      refine (honest m (List.mem_flatMap.mpr ⟨u, hu, hm⟩)).imp_left ?_
      rintro ⟨k, hk, more, h, asked⟩
      rw [same k hk more h] at asked
      obtain ⟨v, hv, asked⟩ := List.mem_flatMap.mp asked
      exact ⟨v, List.mem_flatMap.mpr ⟨k, hk, hv⟩, asked⟩
  have h := (reached n).mp h
  obtain ⟨nodes, keys⟩ := PeWalkMarks.closed work h
  refine ⟨fun m e => (reached m).mpr (nodes m e), fun k e m to_ => (reached m).mpr (keys k e m to_), ?_⟩
  obtain ⟨u, hu, rfl⟩ : ∃ u ∈ jobs.flatMap turns, u.node = n := by
    rcases h with h | ⟨u, hu, h⟩
    · exact work.started n h
    · exact work.taken u hu n ((work.right u hu).queues n h)
  obtain ⟨j, mem, hu⟩ := List.mem_flatMap.mp hu
  exact ⟨j, mem, (does j mem).noted u hu⟩

#print axioms scope_exact

end PeWalkRun
