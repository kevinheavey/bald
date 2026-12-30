import ParFold
import PartialPicks

/-! What a parallel `flat_map_iter` over numbered items collects, if each item gives the `filter_map` of its numbered parts. The closures can be
any, so that a proof about one crate needs no names of closures. -/
open Aeneas Aeneas.Std Result
open core.iter.traits.iterator
open PartialLoop ParFold
namespace ParPicks

theorem same_place {T : Type} {s : Slice T} {xs : List (Std.Usize × T)}
    (are : ∀ p ∈ xs, s.val[p.1.val]? = some p.2) (has : ∀ k : Nat, ∀ x, (0#usize : Std.Usize).val ≤ k → s.val[k]? = some x → ∃ p ∈ xs, p.1.val = k ∧ p.2 = x)
    (k : Std.Usize) (x : T) : (k,x) ∈ xs ↔ s.val[k.val]? = some x := by
  refine ⟨are _,fun h => ?_⟩
  obtain ⟨⟨a,b⟩,mem,e,rfl⟩ := has k.val x (Nat.zero_le _) h
  obtain rfl : a = k := UScalar.eq_of_val_eq e
  exact mem

/-- **Every result of a call is in the list, and nothing else.** `turn` says what the closure of an item returns, and `still` that
the inner one leaves its state alone. -/
theorem picks_all {O T U F G : Type} {par : bald_par.Par} {items : Slice O} {fn : core.ops.function.Fn F (Std.Usize × O)
      (core.iter.adapters.filter_map.FilterMap (core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter T)) G)}
    {inner : core.ops.function.FnMut G (Std.Usize × T) (Option U)} {f : F} (part : O → Slice T) (g : Std.Usize → O → G)
    (turn : ∀ o x s, fn.call f (o,x) = ok s → s = ⟨⟨⟨part x,0⟩,0#usize⟩,g o x⟩) (still : ∀ o x p r, inner.call_mut (g o x) p = ok r → r.2 = g o x)
    {v : alloc.vec.Vec U}
    (run : rayon.iter.ParallelIterator.collect.default (rayon.iter.flat_map_iter.FlatMapIter.Insts.RayonIterParallelIterator
        (rayon.iter.enumerate.Enumerate.Insts.RayonIterParallelIteratorPairUsizeClause0_Clause0_Item
          (rayon.slice.Iter.Insts.RayonIterIndexedParallelIteratorSharedT O)) fn
        (core.iter.traits.collect.IntoIterator.Blanket (IteratorFilterMap (IteratorEnumerate (IteratorSliceIter T)) inner)))
      (alloc.vec.Vec.Insts.RayonIterFromParallelIterator U) ⟨⟨⟨par,items⟩⟩,f⟩ = ok v) :
    (∀ u ∈ v.val, ∃ o x k y, items.val[o.val]? = some x ∧ (part x).val[k.val]? = some y ∧ inner.call_mut (g o x) (k,y) = ok (some u,g o x)) ∧
      ∀ o x k y, items.val[o.val]? = some x → (part x).val[k.val]? = some y → ∃ r, inner.call_mut (g o x) (k,y) = ok (r,g o x) ∧ ∀ u ∈ r, u ∈ v.val := by
  obtain ⟨found,drive,run⟩ := bound run
  have is : v.val = found.all := by
    change bald_par.vec found.all = ok v at run
    unfold bald_par.vec at run
    split at run
    · cases same run; simp
    · simp at run
  have room := items.property
  obtain ⟨ys,num,at_,places⟩ := ParLaws.numbered_ok items.val 0 (by omega)
  obtain ⟨yss,flat,each_⟩ := flat_items (ParLaws.gives_enumerate (ParLaws.gives_iter par items) num) drive
  have member (o : Std.Usize) (x : O) : (o,x) ∈ ys ↔ items.val[o.val]? = some x := by
    have len : ys.length = items.val.length := by rw [← at_,List.length_map]
    have second (n : Nat) (h : n < ys.length) : items.val[n]? = some ys[n].2 := by rw [← at_]; simp [h]
    have first (n : Nat) (h : n < ys.length) : ys[n].1.val = n := by
      have := congrArg (·[n]?) places
      simpa [h,show n < items.val.length by omega] using this
    constructor
    · intro h
      obtain ⟨n,hn,e⟩ := List.mem_iff_getElem.mp h
      have a := first n hn
      have b := second n hn
      rw [e] at a b
      rw [a]; exact b
    · intro h
      obtain ⟨hx,_⟩ := List.getElem?_eq_some_iff.mp h
      have hn : o.val < ys.length := by omega
      have : ys[o.val] = (o,x) := Prod.ext (UScalar.eq_of_val_eq (first _ hn)) (Option.some.inj ((second _ hn).symm.trans h))
      rw [← this]; exact List.getElem_mem hn
  -- One item.
  have one : ∀ p zs, (∃ s it, fn.call f p = ok s ∧ core.iter.traits.collect.IntoIterator.Blanket.into_iter
        (IteratorFilterMap (IteratorEnumerate (IteratorSliceIter T)) inner) s = ok it ∧
        alloc.vec.FromIteratorVec.iterToList (IteratorFilterMap (IteratorEnumerate (IteratorSliceIter T)) inner) it [] = ok zs) →
      (∀ u ∈ zs, ∃ k y, (part p.2).val[k.val]? = some y ∧ inner.call_mut (g p.1 p.2) (k,y) = ok (some u,g p.1 p.2)) ∧
      ∀ k y, (part p.2).val[k.val]? = some y → ∃ r, inner.call_mut (g p.1 p.2) (k,y) = ok (r,g p.1 p.2) ∧ ∀ u ∈ r, u ∈ zs := by
    rintro ⟨o,x⟩ zs ⟨s,it,made,into,list⟩
    obtain rfl := turn _ _ _ made
    cases same into
    obtain ⟨ks,yields,are,has⟩ := PartialPicks.enumerated (part x) 0#usize _ rfl
    obtain ⟨os,calls,made⟩ := PartialPicks.picked yields (still o x) list
    rw [List.reverse_nil,List.nil_append] at made
    subst made
    obtain ⟨len,get⟩ := List.forall₂_iff_get.mp calls
    constructor
    · intro u mem
      obtain ⟨r,there,rfl⟩ := List.mem_filterMap.mp mem
      obtain ⟨n,hn,e⟩ := List.mem_iff_getElem.mp there
      have call := get n (by omega) hn
      simp only [List.get_eq_getElem,e] at call
      exact ⟨_,_,are _ (List.getElem_mem (by omega : n < ks.length)),call⟩
    · intro k y at_
      obtain ⟨n,hn,e⟩ := List.mem_iff_getElem.mp ((same_place are has k y).mpr at_)
      have call := get n hn (by omega)
      simp only [List.get_eq_getElem,e] at call
      refine ⟨_,call,fun u is => List.mem_filterMap.mpr ⟨_,List.getElem_mem (by omega : n < os.length),?_⟩⟩
      exact is
  obtain ⟨len,get⟩ := List.forall₂_iff_get.mp each_
  constructor
  · intro u mem
    rw [is,flat] at mem
    obtain ⟨zs,there,mem⟩ := List.mem_flatten.mp mem
    obtain ⟨n,hn,rfl⟩ := List.mem_iff_getElem.mp there
    obtain ⟨k,y,at_,call⟩ := (one _ _ (get n (by omega) hn)).1 u mem
    exact ⟨_,_,k,y,(member _ _).mp (List.getElem_mem (by omega : n < ys.length)),at_,call⟩
  · intro o x k y object at_
    obtain ⟨n,hn,e⟩ := List.mem_iff_getElem.mp ((member o x).mpr object)
    have h := get n hn (by omega)
    simp only [List.get_eq_getElem,e] at h
    obtain ⟨r,call,has⟩ := (one _ _ h).2 k y at_
    refine ⟨r,call,fun u mem => ?_⟩
    rw [is,flat]
    exact List.mem_flatten.mpr ⟨_,List.getElem_mem (by omega : n < yss.length),has u mem⟩
#print axioms picks_all

/-- What a slice's elements that pass a test become. -/
theorem kept_mapped {T U F G : Type} {test : core.ops.function.FnMut F T Bool} {map : core.ops.function.FnMut G T U} {s : Slice T} {f : F} {g : G}
    (key : T → Bool) (m : T → U) (tests : ∀ x, test.call_mut f x = ok (key x,f)) (maps : ∀ x, map.call_mut g x = ok (m x,g)) {v : alloc.vec.Vec U}
    (run : Iterator.collect.default (IteratorMap (IteratorFilter (IteratorSliceIter T) test) map) (core.iter.traits.collect.FromIteratorVec U)
      ⟨⟨⟨s,0⟩,f⟩,g⟩ = ok v) : v.val = (s.val.filter key).map m := by
  have yields := (((Iterator.Yields.ofSlice s 0).filter test f key fun x _ => tests x).map map g m fun x _ => maps x)
  obtain ⟨u,run',is⟩ := yields.collect (by
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans (by simp))
  rw [← same (run'.symm.trans run),is]
  simp
#print axioms kept_mapped

/-- What `find` gives over a slice with its places. -/
theorem first_place {T F : Type} {test : core.ops.function.FnMut F (Std.Usize × T) Bool} {s : Slice T} {f : F} {j} {r : Option (Std.Usize × T)}
    (run : Iterator.find.default (IteratorEnumerate (IteratorSliceIter T)) test ⟨⟨s,0⟩,0#usize⟩ f = ok (r,j)) (key : T → Bool)
    (tests : ∀ k x, x ∈ s.val → test.call_mut f (k,x) = ok (key x,f)) :
    (r = none → ∀ x ∈ s.val, key x = false) ∧ ∀ k x, r = some (k,x) → s.val[k.val]? = some x ∧ key x = true := by
  obtain ⟨xs,yields,are,has⟩ := PartialPicks.enumerated s 0#usize _ rfl
  obtain ⟨_,found,_⟩ := yields.find test f (fun p => key p.2) fun p mem => tests p.1 p.2 (List.mem_of_getElem? (are p mem))
  obtain ⟨rfl,_⟩ := Prod.mk.inj (same (found.symm.trans run))
  constructor
  · intro none_ x mem
    obtain ⟨n,at_⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨p,there,_,rfl⟩ := has n x (Nat.zero_le _) at_
    simpa using List.find?_eq_none.mp none_ p there
  · intro k x e
    exact ⟨are _ (List.mem_of_find?_eq_some e),by simpa using List.find?_some e⟩
#print axioms first_place
end ParPicks
