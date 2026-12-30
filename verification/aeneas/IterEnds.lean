import PartialLoop
import PartialPicks

/-! What the parts of a chain of iterators gave out, if something ran the chain to its end. All that is known is that the run returned. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
open core.iter.traits.iterator core.iter.traits.collect
namespace IterEnds

variable {I J T U F : Type}

/-- The iterator comes to its end from here, and all that it gives out before that has the property. -/
def Ends (it : Iterator I T) (P : T → Prop) (i : I) : Prop := ∃ xs, it.Yields i xs ∧ ∀ x ∈ xs, P x

variable {it : Iterator I T} {P : T → Prop} {i j : I}

theorem same {α : Type} {a b : α} (h : ok a = ok b) : a = b := by simpa using h

theorem Ends.stop (h : it.next i = ok (none, j)) : Ends it P i := ⟨[], .nil h, nofun⟩
theorem Ends.more {x : T} (h : it.next i = ok (some x, j)) (one : P x) (rest : Ends it P j) : Ends it P i := by
  obtain ⟨xs, yields, all⟩ := rest
  exact ⟨x :: xs, .cons h yields, by simpa using ⟨one, all⟩⟩

/-- By its first step. -/
theorem Ends.rec_ {Q : I → Prop} (stop : ∀ i j, it.next i = ok (none, j) → Q i)
    (more : ∀ i j x, it.next i = ok (some x, j) → P x → Ends it P j → Q j → Q i) (h : Ends it P i) : Q i := by
  obtain ⟨xs, yields, all⟩ := h
  induction yields with
  | nil h => exact stop _ _ h
  | cons h yields ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at all
    exact more _ _ _ h all.1 ⟨_, yields, all.2⟩ (ih all.2)

theorem Ends.imp {Q : T → Prop} (h : Ends it P i) (weak : ∀ x, P x → Q x) : Ends it Q i := by
  obtain ⟨xs, yields, all⟩ := h
  exact ⟨xs, yields, fun x mem => weak x (all x mem)⟩

/-- A closure that keeps nothing. -/
abbrev Still {A B : Type} (fn : core.ops.function.FnMut F A B) (f : F) : Prop := ∀ x r, fn.call_mut f x = ok r → r.2 = f

/-- The closure ran on each item. -/
theorem map {fn : core.ops.function.FnMut F T U} {f : F} (still : Still fn f) {Q : U → Prop} (h : Ends (IteratorMap it fn) Q ⟨i, f⟩) :
    Ends it (fun x => ∃ y, fn.call_mut f x = ok (y, f) ∧ Q y) i := by
  refine Ends.rec_ (Q := fun s => s.f = f → Ends it _ s.iter) (fun s t h keeps => ?_) (fun s t y h one _ ih keeps => ?_) h rfl
  · change core.iter.adapters.map.Map.next _ _ s = _ at h
    unfold core.iter.adapters.map.Map.next at h
    obtain ⟨⟨o, j⟩, step, h⟩ := bound h
    cases o with
    | none => exact .stop step
    | some x =>
      obtain ⟨⟨y, g⟩, called, h⟩ := bound h
      cases same h
  · change core.iter.adapters.map.Map.next _ _ s = _ at h
    unfold core.iter.adapters.map.Map.next at h
    obtain ⟨⟨o, j⟩, step, h⟩ := bound h
    cases o with
    | none => cases same h
    | some x =>
      obtain ⟨⟨y', g⟩, called, h⟩ := bound h
      cases same h
      rw [keeps] at called
      have kept := still _ _ called
      dsimp only at kept
      subst kept
      exact .more step ⟨_, called, one⟩ (ih rfl)

theorem chain {jt : Iterator J T} {b : J} (h : Ends (IteratorChain it jt) P ⟨some i, b⟩) : Ends it P i ∧ Ends jt P b := by
  refine Ends.rec_ (Q := fun s => (∀ a, s.first = some a → Ends it P a) ∧ Ends jt P s.second) (fun s t h => ?_) (fun s t y h one _ ih => ?_) h |>.imp_left fun f => f i rfl
  · change core.iter.adapters.chain.Chain.next _ _ s = _ at h
    unfold core.iter.adapters.chain.Chain.next at h
    cases first : s.first with
    | some a =>
      rw [first] at h
      obtain ⟨⟨o, a'⟩, step, h⟩ := bound h
      cases o with
      | some => cases same h
      | none =>
        obtain ⟨⟨o, b'⟩, step', h⟩ := bound h
        cases same h
        exact ⟨fun _ e => by cases e; exact .stop step, .stop step'⟩
    | none =>
      rw [first] at h
      obtain ⟨⟨o, b'⟩, step', h⟩ := bound h
      cases same h
      exact ⟨nofun, .stop step'⟩
  · change core.iter.adapters.chain.Chain.next _ _ s = _ at h
    unfold core.iter.adapters.chain.Chain.next at h
    cases first : s.first with
    | some a =>
      rw [first] at h
      obtain ⟨⟨o, a'⟩, step, h⟩ := bound h
      cases o with
      | some =>
        cases same h
        exact ⟨fun _ e => by cases e; exact .more step one (ih.1 _ rfl), ih.2⟩
      | none =>
        obtain ⟨⟨o, b'⟩, step', h⟩ := bound h
        cases same h
        exact ⟨fun _ e => by cases e; exact .stop step, .more step' one ih.2⟩
    | none =>
      rw [first] at h
      obtain ⟨⟨o, b'⟩, step', h⟩ := bound h
      cases same h
      exact ⟨nofun, .more step' one ih.2⟩

theorem filter_map {fn : core.ops.function.FnMut F T (Option U)} {f : F} (still : Still fn f) {Q : U → Prop} (h : Ends (IteratorFilterMap it fn) Q ⟨i, f⟩) :
    Ends it (fun x => ∀ y, fn.call_mut f x = ok (some y, f) → Q y) i := by
  let G := Ends it fun x => ∀ y, fn.call_mut f x = ok (some y, f) → Q y
  -- One call of `next` passes over what the closure leaves out.
  have back {s t : core.iter.adapters.filter_map.FilterMap I F} {o} (keeps : s.f = f) (run : core.iter.adapters.filter_map.FilterMap.next it fn s = ok (o, t))
      (rest : ∀ y, o = some y → Q y ∧ (t.f = f → G t.inner)) : G s.inner := by
    refine Classical.byContradiction fun no => ?_
    unfold core.iter.adapters.filter_map.FilterMap.next at run
    refine returns (fun s => s.f = f ∧ ¬G s.inner) (fun r => ¬∀ y, r.1 = some y → Q y ∧ (r.2.f = f → G r.2.inner)) (fun s r inv body => ?_) ⟨keeps, no⟩ run rest
    obtain ⟨rfl, no⟩ := inv
    obtain ⟨⟨x, j⟩, step, body⟩ := bound body
    cases x with
    | none => exact absurd (.stop step) no
    | some x =>
      obtain ⟨⟨y, g⟩, called, body⟩ := bound body
      have kept := still _ _ called
      dsimp only at kept
      subst kept
      cases y with
      | none =>
        cases same body
        exact ⟨rfl, fun rest => no (.more step (fun z hz => by cases same (called.symm.trans hz)) rest)⟩
      | some y =>
        cases same body
        exact fun all => no (.more step (fun z hz => by cases same (called.symm.trans hz); exact (all _ rfl).1) ((all _ rfl).2 rfl))
  exact Ends.rec_ (Q := fun s => s.f = f → G s.inner) (fun s t h keeps => back keeps h fun _ e => by cases e)
    (fun s t y h one _ ih keeps => back keeps h fun _ e => by cases e; exact ⟨one, ih⟩) h rfl

theorem filter {fn : core.ops.function.FnMut F T Bool} {f : F} (still : Still fn f) (h : Ends (IteratorFilter it fn) P ⟨i, f⟩) :
    Ends it (fun x => fn.call_mut f x = ok (true, f) → P x) i := by
  let G := Ends it fun x => fn.call_mut f x = ok (true, f) → P x
  have back {s t : core.iter.adapters.filter.Filter I F} {o} (keeps : s.pred = f) (run : core.iter.adapters.filter.Filter.next it fn s = ok (o, t))
      (rest : ∀ y, o = some y → P y ∧ (t.pred = f → G t.inner)) : G s.inner := by
    refine Classical.byContradiction fun no => ?_
    unfold core.iter.adapters.filter.Filter.next at run
    refine returns (fun s => s.pred = f ∧ ¬G s.inner) (fun r => ¬∀ y, r.1 = some y → P y ∧ (r.2.pred = f → G r.2.inner)) (fun s r inv body => ?_) ⟨keeps, no⟩ run rest
    obtain ⟨rfl, no⟩ := inv
    obtain ⟨⟨x, j⟩, step, body⟩ := bound body
    cases x with
    | none => exact absurd (.stop step) no
    | some x =>
      obtain ⟨⟨y, g⟩, called, body⟩ := bound body
      have kept := still _ _ called
      dsimp only at kept
      subst kept
      cases y with
      | false =>
        cases same body
        exact ⟨rfl, fun rest => no (.more step (fun hz => by cases same (called.symm.trans hz)) rest)⟩
      | true =>
        cases same body
        exact fun all => no (.more step (fun _ => (all _ rfl).1) ((all _ rfl).2 rfl))
  exact Ends.rec_ (Q := fun s => s.pred = f → G s.inner) (fun s t h keeps => back keeps h fun _ e => by cases e)
    (fun s t y h one _ ih keeps => back keeps h fun _ e => by cases e; exact ⟨one, ih⟩) h rfl

/-- For each item, the iterator that the closure makes of it comes to its end too. -/
theorem flat_map {A V : Type} {ot : Iterator I A} {into : IntoIterator V T J} {fn : core.ops.function.FnMut F A V} {f : F} (still : Still fn f)
    (h : Ends (IteratorFlatMap ot into fn) P ⟨some i, f, none⟩) :
    Ends ot (fun x => ∃ v j, fn.call_mut f x = ok (v, f) ∧ into.into_iter v = ok j ∧ Ends into.iteratorInst P j) i := by
  let G := Ends ot fun x => ∃ v j, fn.call_mut f x = ok (v, f) ∧ into.into_iter v = ok j ∧ Ends into.iteratorInst P j
  let H (s : core.iter.adapters.flatten.FlatMap I V F T J) : Prop := (∀ j, s.inner = some j → Ends into.iteratorInst P j) ∧ ∀ i, s.outer = some i → G i
  have back {s t : core.iter.adapters.flatten.FlatMap I V F T J} {o} (keeps : s.callback = f) (run : core.iter.adapters.flatten.FlatMap.next ot into fn s = ok (o, t))
      (rest : ∀ y, o = some y → P y ∧ (t.callback = f → H t)) : H s := by
    refine Classical.byContradiction fun no => ?_
    unfold core.iter.adapters.flatten.FlatMap.next at run
    refine returns (fun s => s.callback = f ∧ ¬H s) (fun r => ¬∀ y, r.1 = some y → P y ∧ (r.2.callback = f → H r.2)) (fun s r inv body => ?_) ⟨keeps, no⟩ run rest
    obtain ⟨rfl, no⟩ := inv
    split at body
    · rename_i j inner
      obtain ⟨⟨x, j'⟩, step, body⟩ := bound body
      cases x with
      | some x =>
        cases same body
        refine fun all => no ?_
        obtain ⟨one, rest⟩ := all _ rfl
        obtain ⟨a, b⟩ := rest rfl
        exact ⟨fun k e => (by rw [inner] at e; cases e; exact .more step one (a _ rfl)), b⟩
      | none =>
        cases same body
        exact ⟨rfl, fun rest => no ⟨fun k e => (by rw [inner] at e; cases e; exact .stop step), rest.2⟩⟩
    · rename_i inner
      split at body
      · rename_i outer
        exact absurd ⟨fun _ e => (by rw [inner] at e; cases e), fun _ e => by rw [outer] at e; cases e⟩ no
      · rename_i k outer
        obtain ⟨⟨x, k'⟩, step, body⟩ := bound body
        cases x with
        | none => exact absurd ⟨fun _ e => (by rw [inner] at e; cases e), fun _ e => by rw [outer] at e; cases e; exact .stop step⟩ no
        | some x =>
          obtain ⟨⟨v, g⟩, called, body⟩ := bound body
          obtain ⟨j, made, body⟩ := bound body
          have kept := still _ _ called
          dsimp only at kept
          subst kept
          cases same body
          refine ⟨rfl, fun rest => no ⟨fun _ e => (by rw [inner] at e; cases e), fun _ e => ?_⟩⟩
          rw [outer] at e
          cases e
          exact .more step ⟨v, j, called, made, rest.1 _ rfl⟩ (rest.2 _ rfl)
  exact (Ends.rec_ (Q := fun s => s.callback = f → H s) (fun s t h keeps => back keeps h fun _ e => by cases e)
    (fun s t y h one _ ih keeps => back keeps h fun _ e => by cases e; exact ⟨one, ih⟩) h rfl).2 i rfl

/-! ### Lists -/

theorem slice {P : T → Prop} {s : Slice T} (h : Ends (IteratorSliceIter T) P ⟨s, 0⟩) : ∀ x ∈ s.val, P x := by
  obtain ⟨xs, yields, all⟩ := h
  have := yields.unique (Iterator.Yields.ofSlice s 0)
  rw [List.drop_zero] at this
  rwa [this] at all

theorem option {P : T → Prop} {o : Option T} (h : Ends (IteratorIntoIterOption T) P ⟨o⟩) : ∀ x, o = some x → P x := by
  obtain ⟨xs, yields, all⟩ := h
  rw [yields.unique (Iterator.Yields.ofOption o)] at all
  rintro x rfl
  exact all x (by simp)

theorem numbered {P : Std.Usize × T → Prop} {s : Slice T} (h : Ends (IteratorEnumerate (IteratorSliceIter T)) P ⟨⟨s, 0⟩, 0#usize⟩) :
    ∀ (k : Std.Usize) x, s.val[k.val]? = some x → P (k, x) := by
  obtain ⟨xs, yields, all⟩ := h
  obtain ⟨ys, yields', _, every⟩ := PartialPicks.enumerated s 0#usize s.val (by simp)
  rw [yields.unique yields'] at all
  intro k x at_
  obtain ⟨p, mem, one, two⟩ := every k.val x (Nat.zero_le _) at_
  have : p = (k, x) := Prod.ext (UScalar.eq_of_val_eq one) two
  exact this ▸ all p mem

/-! ### Runs to the end -/

/-- `max` has seen everything. The model is that of the catalog. -/
theorem fold {B : Type} {step : B → T → Result B} {fn : core.ops.function.FnMut Unit (B × T) B} (is : ∀ b x, fn.call_mut () (b, x) = (do let a ← step b x; ok (a, ())))
    {le : B → B → Prop} (refl : ∀ b, le b b) {below : T → B → Prop} (one : ∀ b x a r, step b x = ok a → le a r → le b r ∧ below x r) {b r : B}
    (run : Iterator.fold.default it fn i b () = ok r) : Ends it (fun x => below x r) i ∧ le b r := by
  let H (s : I × B × Unit) : Prop := Ends it (fun x => below x r) s.1 ∧ le s.2.1 r
  refine Classical.byContradiction fun no => ?_
  unfold Iterator.fold.default at run
  refine returns (fun s => ¬H s) (fun a => a ≠ r) (fun s a inv body => ?_) (show ¬H (i, b, ()) from no) run rfl
  obtain ⟨i, b, ⟨⟩⟩ := s
  obtain ⟨⟨x, j⟩, next_, body⟩ := bound body
  cases x with
  | none =>
    cases same body
    rintro rfl
    exact inv ⟨.stop next_, refl _⟩
  | some x =>
    obtain ⟨⟨a, ⟨⟩⟩, called, body⟩ := bound body
    cases same body
    rw [is] at called
    obtain ⟨a', stepped, e⟩ := bound called
    cases same e
    refine fun rest => inv ?_
    obtain ⟨low, here⟩ := one _ _ _ r stepped rest.2
    exact ⟨.more next_ here rest.1, low⟩

end IterEnds
