import ResolveExtractPipeline
import ParLaws
import PartialLoop
import LoopWalk

/-! `append_runs` puts slices behind a vector, in order, whether one thread copies them or several. -/
open Aeneas Aeneas.Std Result ControlFlow bald_resolve_extract_pipeline
open core.iter.traits.iterator (Iterator)
namespace AppendRuns
open PartialLoop (bound)

/-- An iterator that has to have `n` items gives all that it has. -/
theorem exactly_all {I T : Type} {it : Iterator I T} {ys : List T} : ∀ {n : Nat} {i : I} {xs : List T}, it.Yields i ys → bald_par.exactly it.next n i = ok xs → xs = ys := by
  induction ys with
  | nil =>
    intro n i xs h run
    cases h with | nil stop =>
    cases n with
    | zero =>
      unfold bald_par.exactly at run
      have run := (Straight.pass stop _).symm.trans run
      exact (ParseRun.same run).symm
    | succ n =>
      unfold bald_par.exactly at run
      have run := (Straight.pass stop _).symm.trans run
      simp at run
  | cons y ys ih =>
    intro n i xs h run
    cases h with | cons step rest =>
    cases n with
    | zero =>
      unfold bald_par.exactly at run
      have run := (Straight.pass step _).symm.trans run
      simp at run
    | succ n =>
      unfold bald_par.exactly at run
      have run := (Straight.pass step _).symm.trans run
      obtain ⟨zs, more, run⟩ := bound run
      cases ParseRun.same run
      rw [ih rest more]
#print axioms exactly_all

theorem numbered_items {α : Type} : ∀ {xs : List α} {n : Nat} {out : List (Std.Usize × α)}, bald_par.numbered n xs = ok out → out.map Prod.snd = xs := by
  intro xs
  induction xs with
  | nil => intro n out h; cases ParseRun.same h; rfl
  | cons x xs ih =>
    intro n out h
    obtain ⟨i, _, h⟩ := bound h
    obtain ⟨ys, more, h⟩ := bound h
    cases ParseRun.same h
    rw [List.map_cons, ih more]

theorem each_back {α β : Type} {f : α → Result β} {P : α → β → Prop} : ∀ {xs : List α} {ys : List β}, bald_par.each f xs = ok ys → (∀ x ∈ xs, ∀ y, f x = ok y → P x y) → List.Forall₂ P xs ys := by
  intro xs
  induction xs with
  | nil => intro ys h _; cases ParseRun.same h; exact .nil
  | cons x xs ih =>
    intro ys h all
    obtain ⟨y, one, h⟩ := bound h
    obtain ⟨zs, more, h⟩ := bound h
    cases ParseRun.same h
    exact .cons (all x (by simp) y one) (ih more fun z hz => all z (List.mem_cons_of_mem _ hz))

theorem mapped {α β : Type} {g : α → β} {xs : List α} {ys : List β} (h : List.Forall₂ (fun x y => y = g x) xs ys) : ys = xs.map g := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [h, ih]; rfl

/-- The items of all runs, one run after the other. -/
theorem runs_all {I T : Type} {it : Iterator I T} {offset hint} {runs : bald_par.Items I} {contents : I → List T} (yields : ∀ i ∈ runs.all, it.Yields i (contents i)) {v : alloc.vec.Vec T}
    (run : bald_par.collectRuns offset hint it.next runs = ok v) : v.val = (runs.all.map contents).flatten := by
  unfold bald_par.collectRuns at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨numbers, h1, run⟩ := bound run
  obtain ⟨parts, h2, run⟩ := bound run
  have all := numbered_items h1
  have each_ := each_back (P := fun (x : Std.Usize × I) (y : List T) => y = contents x.2) h2 fun ⟨k, i⟩ hx y h => by
    obtain ⟨_, _, h⟩ := bound h
    obtain ⟨_, _, h⟩ := bound h
    obtain ⟨_, _, h⟩ := bound h
    obtain ⟨_, _, h⟩ := bound h
    obtain ⟨_, _, h⟩ := bound h
    obtain ⟨_, _, h⟩ := bound h
    exact exactly_all (yields i (by rw [← all]; exact List.mem_map_of_mem hx)) h
  rw [ParLaws.vec_val run]
  congr 1
  rw [← all, List.map_map]
  exact mapped each_
#print axioms runs_all

theorem extended {T : Type} (clone : core.clone.Clone T) (plain : ∀ x, clone.clone x = ok x) {v w : alloc.vec.Vec T} {s : Slice T} (run : alloc.vec.Vec.extend_from_slice clone v s = ok w) : w.val = v.val ++ s.val := by
  unfold alloc.vec.Vec.extend_from_slice at run
  split at run
  · obtain ⟨s', copy, run⟩ := bound run
    obtain ⟨m, copy', same, _⟩ := Straight.result (List.clone_spec (clone := clone.clone) (l := s.val) fun x _ => plain x)
    cases ParseRun.same (copy.symm.trans copy')
    cases ParseRun.same run
    simp [same]
  · simp at run

section
variable {σ : Type} [Foreign σ] [Calls σ]
variable {T I : Type} (copy : core.marker.Copy T) (it : Iterator I (Slice T))

omit [Foreign σ] [Calls σ] in
theorem loop_all (plain : ∀ x, copy.cloneInst.clone x = ok x) (runs : List (Slice T)) : ∀ {iter : alloc.vec.into_iter.IntoIter (Slice T)} {v w : alloc.vec.Vec T}, iter.val = runs →
    bald_parallel_write.append_runs_loop copy iter v = ok w → w.val = v.val ++ (runs.map (·.val)).flatten := by
  induction runs with
  | nil =>
    intro iter v w e run
    unfold bald_parallel_write.append_runs_loop at run
    rw [LoopWalk.unroll] at run
    obtain ⟨r, body, run⟩ := bound run
    unfold bald_parallel_write.append_runs_loop.body at body
    obtain ⟨⟨o, iter'⟩, next, body⟩ := bound body
    unfold alloc.vec.into_iter.IteratorIntoIter.next at next
    split at next
    · cases ParseRun.same next
      cases ParseRun.same body
      cases ParseRun.same run
      simp
    · rename_i h; rw [show iter.val = [] from e] at h; cases h
  | cons s runs ih =>
    intro iter v w e run
    unfold bald_parallel_write.append_runs_loop at run
    rw [LoopWalk.unroll] at run
    obtain ⟨r, body, run⟩ := bound run
    unfold bald_parallel_write.append_runs_loop.body at body
    obtain ⟨⟨o, iter'⟩, next, body⟩ := bound body
    unfold alloc.vec.into_iter.IteratorIntoIter.next at next
    split at next
    · rename_i h; rw [show iter.val = s :: runs from e] at h; cases h
    · rename_i h
      rw [show iter.val = s :: runs from e] at h
      injection h with h1 h2
      cases ParseRun.same next
      obtain ⟨v', ext, body⟩ := bound body
      cases ParseRun.same body
      have rest := ih (iter := .from _ _) (by simpa using h2.symm) run
      rw [rest, extended _ plain ext, ← h1]
      simp

omit [Foreign σ] [Calls σ] in
theorem collected {J U : Type} {jt : Iterator J U} {j : J} {xs : List U} {v : alloc.vec.Vec U} (h : jt.Yields j xs)
    (run : Iterator.collect.default jt (core.iter.traits.collect.FromIteratorVec U) j = ok v) : v.val = xs := by
  unfold Iterator.collect.default at run
  change alloc.vec.FromIteratorVec.from_iter _ _ = _ at run
  unfold alloc.vec.FromIteratorVec.from_iter at run
  obtain ⟨_, h1, run⟩ := bound run
  cases ParseRun.same h1
  obtain ⟨l, h2, run⟩ := bound run
  cases ParseRun.same (h2.symm.trans (h.contents []))
  split at run
  · cases ParseRun.same run; simp
  · simp at run

theorem parallel_all {par : bald_par.Par} {runs : alloc.vec.Vec (Slice T)} {v r : alloc.vec.Vec T}
    (run : bald_parallel_write.append_parallel (σ := σ) copy par v runs = ok r) : r.val = v.val ++ (runs.val.map (·.val)).flatten := by
  unfold bald_parallel_write.append_parallel at run
  dsimp only at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨offsets, _, run⟩ := bound run
  obtain ⟨ii, h1, run⟩ := bound run
  obtain ⟨parts, h2, h3⟩ := bound run
  cases ParseRun.same h1
  cases ParseRun.same h2
  unfold bald_parallel_write.runs.extend at h3
  obtain ⟨its, drive, h3⟩ := bound h3
  obtain ⟨all, gather, h3⟩ := bound h3
  have same : its.all = runs.val.map fun s => (⟨⟨s, 0⟩⟩ : core.iter.adapters.copied.Copied (core.slice.iter.Iter T)) := by
    refine ParLaws.driven ?_ drive
    exact ParLaws.gives_map _ () (ParLaws.gives_vec par runs) (ParLaws.each_pure _ (fun s : Slice T => (⟨⟨s, 0⟩⟩ : core.iter.adapters.copied.Copied (core.slice.iter.Iter T))) _ fun s _ => (Straight.pass (x := (⟨s, 0⟩ : core.slice.iter.Iter T)) rfl _).trans rfl)
  have whole := runs_all (contents := fun c => c.it.slice.val) (fun c hc => by
    rw [same] at hc
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hc
    simpa using (Iterator.Yields.ofSlice s 0).copied copy) gather
  rw [ParLaws.vec_val h3, whole, same, List.map_map]; rfl

/-- **`append_runs` appends the slices that the iterator gives**, in order. `plain` says that a copy is the value itself. -/
theorem runs_exact (plain : ∀ x, copy.cloneInst.clone x = ok x) {par pool} {v w : alloc.vec.Vec T} {i : I} {ls : List (Slice T)} (gives : it.Yields i ls)
    (run : bald_parallel_write.append_runs (σ := σ) copy it par pool v i = ok w) : w.val = v.val ++ (ls.map (·.val)).flatten := by
  unfold bald_parallel_write.append_runs at run
  obtain ⟨f, h1, run⟩ := bound run
  cases ParseRun.same h1
  obtain ⟨runs, h2, run⟩ := bound run
  have some_ := collected (gives.filter (bald_parallel_write.append_runs.closure.Insts.CoreOpsFunctionFnMutTupleShared4Shared3SliceBool copy it) () (fun s => !decide (s.val.length = 0)) fun s _ => by
    refine (Straight.pass (x := decide (s.val.length = 0)) (by simp [core.slice.Slice.is_empty, Slice.length]) _).trans ?_
    simp) h2
  have flat : (runs.val.map (·.val)).flatten = (ls.map (·.val)).flatten := by
    rw [some_]
    clear gives some_ h2 run
    induction ls with
    | nil => rfl
    | cons s ls ih =>
      by_cases e : s.val.length = 0
      · rw [List.filter_cons_of_neg (by simp [e]), ih, List.map_cons, List.flatten_cons, List.length_eq_zero_iff.mp e, List.nil_append]
      · rw [List.filter_cons_of_pos (by simp [e]), List.map_cons, List.flatten_cons, ih, List.map_cons, List.flatten_cons]
  rw [← flat]
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  split at run
  · obtain ⟨iter, h3, run⟩ := bound run
    cases ParseRun.same h3
    exact loop_all copy plain _ rfl run
  · obtain ⟨⟨front, _⟩, taken, last⟩ := bound run
    have taken : front = v := (Prod.mk.inj (ParseRun.same ((Straight.pass (x := alloc.vec.Vec.new T) rfl _).symm.trans taken))).1.symm
    subst taken
    cases pool with
    | none => exact parallel_all copy last
    | some p => exact parallel_all copy last
#print axioms runs_exact
end
end AppendRuns
