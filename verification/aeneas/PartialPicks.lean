import PartialLoop
import IteratorIndex

/-! What a `filter_map` over a finite iterator has given, if it returned. The callback may fail elsewhere. -/
open Aeneas Aeneas.Std Result
open core.iter.traits.iterator core.iter.adapters
open PartialLoop (bound)
namespace PartialPicks

private theorem same {α : Type} {a b : α} (h : ok a = ok b) : a = b := by simpa using h

variable {I F T U : Type} {it : Iterator I T} {fn : core.ops.function.FnMut F T (Option U)} {f : F}

private theorem list_end {i j : I} {acc : List T} (h : it.next i = ok (none,j)) : alloc.vec.FromIteratorVec.iterToList it i acc = ok acc.reverse := by
  rw [alloc.vec.FromIteratorVec.iterToList,h]; simp

private theorem list_more {i j : I} {x : T} {acc : List T} (h : it.next i = ok (some x,j)) :
    alloc.vec.FromIteratorVec.iterToList it i acc = alloc.vec.FromIteratorVec.iterToList it j (x :: acc) := by
  rw [alloc.vec.FromIteratorVec.iterToList,h]; simp

/-- **If the list was collected, every call returned, and the list has the results that aren't `None`.** -/
theorem picked {i : I} {xs : List T} (y : it.Yields i xs) (still : ∀ x r, fn.call_mut f x = ok r → r.2 = f) : ∀ {acc ys : List U},
    alloc.vec.FromIteratorVec.iterToList (IteratorFilterMap it fn) ⟨i,f⟩ acc = ok ys →
      ∃ os : List (Option U), List.Forall₂ (fun x o => fn.call_mut f x = ok (o,f)) xs os ∧ ys = acc.reverse ++ os.filterMap id := by
  induction y with
  | @nil s t stop =>
    intro acc ys run
    have : (IteratorFilterMap it fn).next ⟨s,f⟩ = ok (none,⟨t,f⟩) := by
      change filter_map.FilterMap.next it fn ⟨s,f⟩ = _
      unfold filter_map.FilterMap.next
      rw [loop.eq_def]; simp [stop]
    rw [list_end this] at run
    exact ⟨[],.nil,by simpa using (same run).symm⟩
  | @cons s t x xs next _ ih =>
    intro acc ys run
    -- The first call has returned, since the list did.
    have turn : (IteratorFilterMap it fn).next ⟨s,f⟩ = (do
        let (u,g) ← fn.call_mut f x
        match u with
        | none => (IteratorFilterMap it fn).next ⟨t,g⟩
        | some u => ok (some u,⟨t,g⟩)) := by
      change filter_map.FilterMap.next it fn ⟨s,f⟩ = _
      unfold filter_map.FilterMap.next
      rw [loop.eq_def]
      simp only [next,bind_ok,uncurry_apply_pair]
      refine (Aeneas.Std.bind_assoc _ _ _).trans ?_
      refine congrArg (Aeneas.Std.bind (fn.call_mut f x)) (funext fun r => ?_)
      obtain ⟨_|u,g⟩ := r
      · simp [filter_map.FilterMap.next]
      · simp
    obtain ⟨⟨o,g⟩,call⟩ : ∃ r, fn.call_mut f x = ok r := by
      rw [alloc.vec.FromIteratorVec.iterToList] at run
      obtain ⟨r,one,_⟩ := bound run
      rw [turn] at one
      obtain ⟨r,call,_⟩ := bound one
      exact ⟨r,call⟩
    obtain rfl : g = f := still _ _ call
    rw [call] at turn
    simp only [bind_ok,uncurry_apply_pair] at turn
    cases o with
    | none =>
      have : alloc.vec.FromIteratorVec.iterToList (IteratorFilterMap it fn) ⟨t,g⟩ acc = ok ys := by
        rw [← run,alloc.vec.FromIteratorVec.iterToList]; conv_rhs => rw [alloc.vec.FromIteratorVec.iterToList]
        exact congrArg (Aeneas.Std.bind · _) turn.symm
      obtain ⟨os,each,is⟩ := ih this
      exact ⟨none :: os,.cons call each,by simpa using is⟩
    | some u =>
      rw [list_more turn] at run
      obtain ⟨os,each,is⟩ := ih run
      exact ⟨some u :: os,.cons call each,by simpa using is⟩

#print axioms picked

/-- **What `retain` leaves**, if it returned: the test has returned for each element, and those that pass are left. -/
theorem retained {fn : core.ops.function.FnMut F T Bool} {v w : alloc.vec.Vec T} (still : ∀ x r, fn.call_mut f x = ok r → r.2 = f)
    (run : alloc.vec.Vec.retain fn v f = ok w) : ∃ p : T → Bool, (∀ x ∈ v.val, fn.call_mut f x = ok (p x,f)) ∧ w.val = v.val.filter p := by
  classical
  let p (x : T) : Bool := decide (fn.call_mut f x = ok (true,f))
  suffices ∀ {xs ys : List T}, alloc.vec.retainList fn f xs = ok ys → (∀ x ∈ xs, fn.call_mut f x = ok (p x,f)) ∧ ys = xs.filter p by
    unfold alloc.vec.Vec.retain at run
    obtain ⟨ys,one,run⟩ := bound run
    split at run
    · cases same run
      obtain ⟨each,rfl⟩ := this one
      exact ⟨p,each,by simp⟩
    · simp at run
  intro xs
  induction xs with
  | nil => intro ys h; cases same h; simp
  | cons x xs ih =>
    intro ys h
    rw [alloc.vec.retainList] at h
    obtain ⟨⟨b,g⟩,call,_⟩ := bound h
    obtain rfl : g = f := still _ _ call
    rw [call] at h
    simp only [bind_ok,uncurry_apply_pair] at h
    have is : p x = b := by cases b <;> simp [p,call]
    obtain ⟨zs,rest,h⟩ := bound h
    obtain ⟨each,rfl⟩ := ih rest
    cases same h
    exact ⟨by simpa [is,call] using each,by cases b <;> simp [is]⟩
#print axioms retained

/-- What a loop over the items of an iterator returns: each item takes a step, and `inv` says what is still to come. -/
theorem over {S B : Type} {body : I × S → Result (ControlFlow (I × S) B)} (inv : List T → S → Prop) (post : B → Prop)
    (step : ∀ i j x xs s r, it.next i = ok (some x,j) → inv (x :: xs) s → body (i,s) = ok r → ∃ s', r = .cont (j,s') ∧ inv xs s')
    (stop : ∀ i j s r, it.next i = ok (none,j) → inv [] s → body (i,s) = ok r → ∃ b, r = .done b ∧ post b)
    {i : I} {xs : List T} (y : it.Yields i xs) : ∀ {s : S} {b : B}, inv xs s → loop body (i,s) = ok b → post b := by
  have unroll (x : I × S) : loop body x = (body x >>= fun r => match r with | .cont y => loop body y | .done z => ok z) := by
    rw [loop.eq_def]
    exact congrArg (body x >>= ·) (funext fun r => by cases r <;> rfl)
  induction y with
  | nil next =>
    intro s b here run
    rw [unroll] at run
    obtain ⟨r,one,run⟩ := bound run
    obtain ⟨c,rfl,right⟩ := stop _ _ _ _ next here one
    cases same run
    exact right
  | cons next _ ih =>
    intro s b here run
    rw [unroll] at run
    obtain ⟨r,one,run⟩ := bound run
    obtain ⟨s',rfl,there⟩ := step _ _ _ _ _ _ next here one
    exact ih there run
#print axioms over

/-- The same if the loop has its state in another order and may end early. -/
theorem sweeps {S B X : Type} (pack : I → S → X) {body : X → Result (ControlFlow X B)} (inv : List T → S → Prop) (post : B → Prop)
    (step : ∀ i j x xs s r, it.next i = ok (some x,j) → inv (x :: xs) s → body (pack i s) = ok r →
      (∃ s', r = .cont (pack j s') ∧ inv xs s') ∨ ∃ b, r = .done b ∧ post b)
    (stop : ∀ i j s r, it.next i = ok (none,j) → inv [] s → body (pack i s) = ok r → ∃ b, r = .done b ∧ post b)
    {i : I} {xs : List T} (y : it.Yields i xs) : ∀ {s : S} {b : B}, inv xs s → loop body (pack i s) = ok b → post b := by
  have unroll (x : X) : loop body x = (body x >>= fun r => match r with | .cont y => loop body y | .done z => ok z) := by
    rw [loop.eq_def]
    exact congrArg (body x >>= ·) (funext fun r => by cases r <;> rfl)
  induction y with
  | nil next =>
    intro s b here run
    rw [unroll] at run
    obtain ⟨r,one,run⟩ := bound run
    obtain ⟨c,rfl,right⟩ := stop _ _ _ _ next here one
    cases same run
    exact right
  | cons next _ ih =>
    intro s b here run
    rw [unroll] at run
    obtain ⟨r,one,run⟩ := bound run
    rcases step _ _ _ _ _ _ next here one with ⟨s',rfl,there⟩ | ⟨c,rfl,right⟩
    · exact ih there run
    · cases same run
      exact right
#print axioms sweeps

/-- The elements of a slice from place `n` on, each with its place. -/
theorem enumerated {T : Type} (s : Slice T) (n : Std.Usize) (all : List T) (rest : s.val.drop n.val = all) :
    ∃ xs, (IteratorEnumerate (IteratorSliceIter T)).Yields ⟨⟨s,n.val⟩,n⟩ xs ∧ (∀ p ∈ xs, s.val[p.1.val]? = some p.2) ∧
      ∀ k : Nat, ∀ x, n.val ≤ k → s.val[k]? = some x → ∃ p ∈ xs, p.1.val = k ∧ p.2 = x := by
  induction all generalizing n with
  | nil =>
    refine ⟨[],.nil (Relr.Dynamic.Extracted.stop s n rest),by simp,fun k x le at_ => ?_⟩
    have := List.drop_eq_nil_iff.mp rest
    have := (List.getElem?_eq_some_iff.mp at_).1
    omega
  | cons a all ih =>
    obtain ⟨j,_,next,step,tail,_⟩ := Relr.Dynamic.Extracted.stepEnum s n a all rest
    have here : s.val[n.val]? = some a := by rw [← List.head?_drop,rest]; rfl
    obtain ⟨xs,run,are,has⟩ := ih j tail
    refine ⟨(n,a) :: xs,.cons step run,fun p m => ?_,fun k x le at_ => ?_⟩
    · rcases List.mem_cons.mp m with rfl | m
      · exact here
      · exact are p m
    · by_cases first : k = n.val
      · subst first
        exact ⟨_,List.mem_cons_self,rfl,Option.some.inj (here.symm.trans at_)⟩
      · obtain ⟨p,m,e⟩ := has k x (by omega) at_
        exact ⟨p,List.mem_cons_of_mem _ m,e⟩
#print axioms enumerated

/-- They come in their order, each once. -/
theorem numbered {T : Type} (s : Slice T) (n : Std.Usize) (all : List T) (rest : s.val.drop n.val = all) :
    ∃ xs, (IteratorEnumerate (IteratorSliceIter T)).Yields ⟨⟨s,n.val⟩,n⟩ xs ∧ xs.map (·.2) = all ∧ xs.map (·.1.val) = List.range' n.val all.length := by
  induction all generalizing n with
  | nil => exact ⟨[],.nil (Relr.Dynamic.Extracted.stop s n rest),rfl,rfl⟩
  | cons a all ih =>
    obtain ⟨j,_,up,step,tail,_⟩ := Relr.Dynamic.Extracted.stepEnum s n a all rest
    obtain ⟨xs,run,items,places⟩ := ih j tail
    exact ⟨(n,a) :: xs,.cons step run,by simp [items],by simp [places,up,List.range'_succ]⟩
#print axioms numbered

/-- `filter` keeps what passes. -/
theorem filtered {F T : Type} {fn : core.ops.function.FnOnce F T Bool} {c : F} {q r : Option T} (run : core.option.Option.filter fn q c = ok r) :
    (∀ e, r = some e → q = some e) ∧ ∀ e, q = some e → r = some e ∨ fn.call_once c e = ok false := by
  unfold core.option.Option.filter at run
  cases q with
  | none => cases same run; simp
  | some e =>
    obtain ⟨b,test,run⟩ := bound run
    cases b with
    | true => cases same run; simp
    | false => cases same run; simp [test]
#print axioms filtered
theorem along {α V : Type} {m : Result α} {f g : α → Result V} (h : ∀ x, f x = g x) : (m >>= f) = (m >>= g) := congrArg (m >>= ·) (funext h)

/-- Two ways to go on after the next item are the same if they are for each. -/
theorem forms {α V J : Type} {m : Result (Option α × J)} {f g : Option α × J → Result V} (stop : ∀ j, f (none,j) = g (none,j))
    (more : ∀ x j, f (some x,j) = g (some x,j)) : (m >>= f) = (m >>= g) :=
  congrArg (m >>= ·) (funext fun ⟨o,j⟩ => by cases o; exact stop j; exact more _ j)

/-- A loop that pushes something for each item. `body` may come in any form that computes the same. -/
theorem pushes {U X : Type} {pack : I → alloc.vec.Vec U → X} {body : X → Result (ControlFlow X (alloc.vec.Vec U))} {f : T → U} {i : I} {xs : List T}
    {s w : alloc.vec.Vec U} (run : loop body (pack i s) = ok w)
    (is : ∀ i s, body (pack i s) = (it.next i >>= fun p => match p with
      | (none,_) => ok (.done s)
      | (some x,j) => alloc.vec.Vec.push s (f x) >>= fun t => ok (.cont (pack j t)))) (y : it.Yields i xs) : w.val = s.val++xs.map f := by
  refine sweeps pack (fun rest (t : alloc.vec.Vec U) => t.val++rest.map f = s.val++xs.map f) (fun w => w.val = s.val++xs.map f) ?_ ?_ y rfl run
  · intro i j x rest t r next here h
    rw [is] at h
    obtain ⟨p,one,h⟩ := bound h
    obtain rfl := same (one.symm.trans next)
    obtain ⟨u,push,h⟩ := bound h
    exact .inl ⟨u,(same h).symm,by rw [PartialLoop.pushed _ push,← here]; simp⟩
  · intro i j t r next here h
    rw [is] at h
    obtain ⟨p,one,h⟩ := bound h
    obtain rfl := same (one.symm.trans next)
    exact ⟨t,(same h).symm,by simpa using here⟩
#print axioms pushes

/-- The same if it asks before. -/
theorem pushes_if {U X : Type} {pack : I → alloc.vec.Vec U → X} {body : X → Result (ControlFlow X (alloc.vec.Vec U))} {f : T → U} {ask : T → Result Bool}
    {i : I} {xs : List T} {s w : alloc.vec.Vec U} (run : loop body (pack i s) = ok w)
    (is : ∀ i s, body (pack i s) = (it.next i >>= fun p => match p with
      | (none,_) => ok (.done s)
      | (some x,j) => ask x >>= fun b => if b then alloc.vec.Vec.push s (f x) >>= fun t => ok (.cont (pack j t)) else ok (.cont (pack j s))))
    (y : it.Yields i xs) (yes : T → Bool) (tells : ∀ x b, ask x = ok b → yes x = b) : w.val = s.val++(xs.filter yes).map f := by
  refine sweeps pack (fun rest (t : alloc.vec.Vec U) => t.val++(rest.filter yes).map f = s.val++(xs.filter yes).map f)
    (fun w => w.val = s.val++(xs.filter yes).map f) ?_ ?_ y rfl run
  · intro i j x rest t r next here h
    rw [is] at h
    obtain ⟨p,one,h⟩ := bound h
    obtain rfl := same (one.symm.trans next)
    obtain ⟨b,asked,h⟩ := bound h
    have asked := tells x b asked
    cases b with
    | true =>
      obtain ⟨u,push,h⟩ := bound (show (alloc.vec.Vec.push t (f x) >>= fun t => ok (.cont (pack j t))) = ok r from h)
      exact .inl ⟨u,(same h).symm,by rw [PartialLoop.pushed _ push,← here]; simp [asked]⟩
    | false =>
      exact .inl ⟨t,(same (show ok (.cont (pack j t)) = ok r from h)).symm,by rw [← here]; simp [asked]⟩
  · intro i j t r next here h
    rw [is] at h
    obtain ⟨p,one,h⟩ := bound h
    obtain rfl := same (one.symm.trans next)
    exact ⟨t,(same h).symm,by simpa using here⟩
#print axioms pushes_if
end PartialPicks
