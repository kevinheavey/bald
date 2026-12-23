import IteratorStream

/-! The least item of an iterator, for any transitive order of its items. -/
open Aeneas Aeneas.Std Result
open core.iter.traits.iterator
namespace LeastKey

variable {I T K F B : Type}

/-- A `filter_map` with a pure function reads the items that it keeps. -/
theorem filterMap (it : Iterator I T) (choose : core.ops.function.FnMut F T (Option B)) (f : F) (pick : T → Option B)
    {i : I} {xs : List T} (read : IteratorStream.Reads it.next i xs) (pure_ : ∀ x ∈ xs, choose.call_mut f x = ok (pick x,f)) :
    IteratorStream.Reads (IteratorFilterMap it choose).next ⟨i,f⟩ (xs.filterMap pick) := by
  induction read with
  | @nil i j stop =>
    refine .nil (j := ⟨j,f⟩) ?_
    change core.iter.adapters.filter_map.FilterMap.next _ _ _ = _
    unfold core.iter.adapters.filter_map.FilterMap.next
    rw [loop.eq_def]
    simp [stop]
  | @cons i j x xs step _ ih =>
    have ih := ih fun y m => pure_ y (by simp [m])
    have first := pure_ x (by simp)
    cases e : pick x with
    | some y =>
      rw [List.filterMap_cons_some e]
      refine .cons ?_ ih
      change core.iter.adapters.filter_map.FilterMap.next _ _ _ = _
      unfold core.iter.adapters.filter_map.FilterMap.next
      rw [loop.eq_def]
      simp [step,first,e]
    | none =>
      rw [List.filterMap_cons_none e]
      refine ih.rewind ?_
      change core.iter.adapters.filter_map.FilterMap.next _ _ _ = core.iter.adapters.filter_map.FilterMap.next _ _ _
      unfold core.iter.adapters.filter_map.FilterMap.next
      rw [loop.eq_def]
      simp [step,first,e]

/-- One round of `min_by_key` after another, from the best item so far. -/
private theorem rounds (it : Iterator I T) (ord : core.cmp.Ord K) (key : core.ops.function.FnMut F T K) (f : F) (value : T → K)
    (lt : T → T → Prop) (trans : ∀ x y z, lt x y → lt y z → lt x z) (same : ∀ x, ¬lt x x) (weak : ∀ x y z, ¬lt x y → ¬lt y z → ¬lt x z)
    {i : I} {xs : List T} (read : IteratorStream.Reads it.next i xs) :
    ∀ m, (∀ x ∈ xs, key.call_mut f x = ok (value x,f)) →
    (∀ x ∈ m :: xs, ∀ y ∈ m :: xs, ∃ c, ord.cmp (value x) (value y) = ok c ∧ (c = .gt ↔ lt y x)) →
    ∃ r, loop (fun (s : I × (K × T) × F) => do
      let (item, i) ← it.next s.1
      match item with
      | none => ok (.done (some s.2.1.2))
      | some x =>
        let (k, f) ← key.call_mut s.2.2 x
        let order ← ord.cmp s.2.1.1 k
        match order with
        | Ordering.gt => ok (.cont (i, (k, x), f))
        | _ => ok (.cont (i, s.2.1, f))) (i,(value m,m),f) = ok (some r) ∧ r ∈ m :: xs ∧ ∀ x ∈ m :: xs, ¬lt x r := by
  induction read with
  | @nil i j stop =>
    intro m _ _
    refine ⟨m,?_,by simp,by
      simp only [List.mem_singleton,forall_eq]
      exact same m⟩
    rw [loop.eq_def]
    simp [stop]
  | @cons i j y xs step _ ih =>
    intro m pure_ compare
    have key_ := pure_ y (by simp)
    obtain ⟨c,run,gt⟩ := compare m (by simp) y (by simp)
    have pure_' : ∀ x ∈ xs, key.call_mut f x = ok (value x,f) := fun x h => pure_ x (by simp [h])
    by_cases less : lt y m
    · have e := gt.mpr less
      subst e
      obtain ⟨r,done_,mem,least⟩ := ih y pure_' fun a ha b hb => compare a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
      refine ⟨r,?_,List.mem_cons_of_mem _ mem,fun x hx => ?_⟩
      · rw [loop.eq_def]
        simp only [step,bind_ok,key_,run,uncurry]
        exact done_
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact fun h => least y (by simp) (trans _ _ _ less h)
        · exact least x hx
    · have ne : c ≠ .gt := fun e => less (gt.mp e)
      have sub : ∀ a ∈ m :: xs, a ∈ m :: y :: xs := by
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha <;> simp [*]
      obtain ⟨r,done_,mem,least⟩ := ih m pure_' fun a ha b hb => compare a (sub a ha) b (sub b hb)
      refine ⟨r,?_,sub r mem,fun x hx => ?_⟩
      · rw [loop.eq_def]
        simp only [step,bind_ok,key_,run,uncurry]
        cases c
        · exact done_
        · exact done_
        · exact (ne rfl).elim
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact least _ (by simp)
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact weak _ _ _ less (least m (by simp))
          · exact least x (by simp [hx])

/-- `min_by_key` returns an item with no smaller one, or nothing if there are no items. -/
theorem least (it : Iterator I T) (ord : core.cmp.Ord K) (key : core.ops.function.FnMut F T K) (f : F) (value : T → K)
    (lt : T → T → Prop) (trans : ∀ x y z, lt x y → lt y z → lt x z) (same : ∀ x, ¬lt x x) (weak : ∀ x y z, ¬lt x y → ¬lt y z → ¬lt x z)
    {i : I} {xs : List T} (read : IteratorStream.Reads it.next i xs)
    (pure_ : ∀ x ∈ xs, key.call_mut f x = ok (value x,f))
    (compare : ∀ x ∈ xs, ∀ y ∈ xs, ∃ c, ord.cmp (value x) (value y) = ok c ∧ (c = .gt ↔ lt y x)) :
    ∃ r, Iterator.min_by_key.default it ord key i f = ok r ∧
      match r with
      | none => xs = []
      | some m => m ∈ xs ∧ ∀ x ∈ xs, ¬lt x m := by
  cases read with
  | nil stop => exact ⟨none,by simp [Iterator.min_by_key.default,stop],rfl⟩
  | @cons i j x xs step rest =>
    obtain ⟨r,run,mem,least⟩ := rounds it ord key f value lt trans same weak rest x (fun y h => pure_ y (by simp [h])) compare
    refine ⟨some r,?_,mem,least⟩
    unfold Iterator.min_by_key.default
    simp only [step,bind_ok,pure_ x (by simp),uncurry]
    exact run

end LeastKey
