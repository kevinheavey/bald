import MachoLive
import PartialLoop

/-! One worker of the walk loses no atom: each that it is given, or finds, is expanded or left to another worker. -/
open Aeneas Aeneas.Std Result bald_macho_live
namespace MachoLiveVisit
set_option linter.unusedSimpArgs false

abbrev Ref := bald_macho_ids.AtomId

/-- `Owes t todo` says that with the worker in state `t`, the atoms `todo` are all that is neither expanded nor left to others. -/
structure Contract {T : Type} (worker : walk.Worker T) (Owes : T → List Ref → Prop) : Prop where
  /-- Expanding an atom adds what it is the first to reach. -/
  expand : ∀ t s (stack : alloc.vec.Vec Ref) t' stack', Owes t (stack.val ++ [s]) → worker.expand t s stack = ok (t', stack') → Owes t' stack'.val
  /-- Their order doesn't matter. -/
  order : ∀ t a b, List.Perm a b → Owes t a → Owes t b
  spawn : ∀ t (work : alloc.vec.Vec Ref) rest t', Owes t (work.val ++ rest) → worker.spawn t work = ok t' → Owes t' rest

variable {T : Type} {worker : walk.Worker T} {Owes : T → List Ref → Prop}

theorem pop_ok {v w : alloc.vec.Vec Ref} {o} (h : alloc.vec.Vec.pop v = ok (o, w)) :
    (o = none ∧ v.val = []) ∨ ∃ r, o = some r ∧ v.val = w.val ++ [r] := by
  obtain ⟨_, run, one, two⟩ := Straight.result (alloc.vec.Vec.pop_spec v)
  cases (ok_injective (h.symm.trans run))
  dsimp only at one two
  cases last : v.val.getLast? with
  | none => exact .inl ⟨one.trans last, List.getLast?_eq_none_iff.mp last⟩
  | some r => exact .inr ⟨r, one.trans last, by rw [two]; exact (List.dropLast_append_getLast? r last).symm⟩

theorem split_ok {v a b : alloc.vec.Vec Ref} {i : Std.Usize} (h : alloc.vec.Vec.split_off core.clone.CloneGlobal v i = ok (a, b)) :
    v.val = b.val ++ a.val := by
  unfold alloc.vec.Vec.split_off at h
  split at h
  · cases ok_injective h
    simp [alloc.vec.Vec.from_val, List.take_append_drop]
  · simp at h

/-- **The worker returns, and then owes nothing.** -/
theorem visit_exact (c : Contract worker Owes) {t t' : T} {stack : alloc.vec.Vec Ref} (owes : Owes t stack.val)
    (run : walk.visit worker t stack = ok t') : Owes t' [] := by
  unfold walk.visit walk.visit_loop at run
  refine PartialLoop.returns (fun p : T × alloc.vec.Vec Ref => Owes p.1 p.2.val) (fun t => Owes t []) ?_ owes run
  rintro ⟨t, stack⟩ r owes step
  dsimp only at owes step
  unfold walk.visit_loop.body at step
  -- One atom is expanded.
  have one : ∀ {r}, (do
      let (o, stack1) ← alloc.vec.Vec.pop stack
      match o with
      | none => ok (ControlFlow.done t)
      | some atom =>
        worker.prefetch t (alloc.vec.Vec.deref stack1)
        let (worker1, stack2) ← worker.expand t atom stack1
        ok (ControlFlow.cont (worker1, stack2))) = ok r →
      match r with | .cont y => Owes y.1 y.2.val | .done t => Owes t [] := by
    intro r step
    obtain ⟨⟨o, rest⟩, popped, step⟩ := PartialLoop.bound step
    rcases pop_ok popped with ⟨rfl, none_⟩ | ⟨s, rfl, is⟩
    · cases ok_injective step
      rw [none_] at owes
      exact owes
    rw [is] at owes
    obtain ⟨_, _, step⟩ := PartialLoop.bound step
    obtain ⟨⟨t1, found⟩, expanded, step⟩ := PartialLoop.bound step
    cases ok_injective step
    exact c.expand _ _ _ _ _ owes expanded
  obtain ⟨_, _, step⟩ := PartialLoop.bound step
  split at step
  · obtain ⟨b, _, step⟩ := PartialLoop.bound step
    cases b with
    | false => cases r <;> exact one step
    | true =>
      obtain ⟨_, _, step⟩ := PartialLoop.bound step
      obtain ⟨⟨given, kept⟩, cut, step⟩ := PartialLoop.bound step
      obtain ⟨t2, spawned, step⟩ := PartialLoop.bound step
      cases ok_injective step
      rw [split_ok cut] at owes
      exact c.spawn _ _ _ _ (c.order _ _ _ List.perm_append_comm owes) spawned
  · cases r <;> exact one step

#print axioms visit_exact
end MachoLiveVisit
