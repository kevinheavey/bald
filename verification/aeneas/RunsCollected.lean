import ParLaws
import PartialLoop

/-! What `runs::collect` and `runs::extend` of `bald-parallel-write` give, if they return: the items of all runs in order. -/
open Aeneas Aeneas.Std Result ControlFlow
open core.iter.traits.iterator (Iterator)
namespace RunsCollected
open PartialLoop (bound)

private theorem same {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by simpa using h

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
      exact (same run).symm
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
      cases same run
      rw [ih rest more]

theorem numbered_items {α : Type} : ∀ {xs : List α} {n : Nat} {out : List (Std.Usize × α)}, bald_par.numbered n xs = ok out → out.map Prod.snd = xs := by
  intro xs
  induction xs with
  | nil => intro n out h; cases same h; rfl
  | cons x xs ih =>
    intro n out h
    obtain ⟨i, _, h⟩ := bound h
    obtain ⟨ys, more, h⟩ := bound h
    cases same h
    rw [List.map_cons, ih more]

theorem each_back {α β : Type} {f : α → Result β} {P : α → β → Prop} : ∀ {xs : List α} {ys : List β}, bald_par.each f xs = ok ys → (∀ x ∈ xs, ∀ y, f x = ok y → P x y) → List.Forall₂ P xs ys := by
  intro xs
  induction xs with
  | nil => intro ys h _; cases same h; exact .nil
  | cons x xs ih =>
    intro ys h all
    obtain ⟨y, one, h⟩ := bound h
    obtain ⟨zs, more, h⟩ := bound h
    cases same h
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
end RunsCollected
