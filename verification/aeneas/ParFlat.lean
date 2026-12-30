import ParFold
import PartialPicks

/-! A parallel `flat_map_iter` over numbered items returns, if the closures do. Examples use this. -/
open Aeneas Aeneas.Std Result
open core.iter.traits.iterator
namespace ParFlat

/-- What the closure makes of each item, one after the other. -/
theorem flat_gives {Self Item F T SI Iter : Type} {inst : rayon.iter.ParallelIterator Self Item} {fn : core.ops.function.Fn F Item SI} {into : core.iter.traits.collect.IntoIterator SI T Iter} {i : Self} {f : F} {xs : List Item}
    (h : ParLaws.Gives inst i xs) (g : Item → List T) (one : ∀ x ∈ xs, ∃ s it, fn.call f x = ok s ∧ into.into_iter s = ok it ∧ into.iteratorInst.Yields it (g x)) :
    ParLaws.Gives (rayon.iter.flat_map_iter.FlatMapIter.Insts.RayonIterParallelIterator inst fn into) ⟨i,f⟩ (xs.flatMap g) := by
  obtain ⟨r,drive,rfl⟩ := h
  let inner := fun x => do
        let s ← fn.call f x
        let it ← into.into_iter s
        alloc.vec.FromIteratorVec.iterToList into.iteratorInst it []
  have run : bald_par.each inner r.all = ok (r.all.map g) := by
    refine ParLaws.each_pure _ _ _ fun x m => ?_
    obtain ⟨s,it,a,b,c⟩ := one x m
    exact (Straight.pass a _).trans ((Straight.pass b _).trans (by simpa using c.contents []))
  obtain ⟨r',step,items⟩ := ParLaws.mapRuns_ok (fun _ xs => do let all ← bald_par.each inner xs; ok all.flatten) (by
    intro _ xs ys out h
    obtain ⟨all,h,e⟩ := PartialLoop.bound h
    obtain ⟨a,b,ha,hb,rfl⟩ := ParLaws.each_append h
    refine ⟨a.flatten,b.flatten,by simp only [ha,bind_ok],by simp only [hb,bind_ok],?_⟩
    rw [← ParFold.same e,List.flatten_append]) r.runs 0 (r.all.map g).flatten (by change (do let all ← bald_par.each inner r.all; ok all.flatten) = _; rw [run]; exact Straight.pass rfl _)
  refine ⟨⟨r.par,r'⟩,?_,?_⟩
  · simp only [rayon.iter.flat_map_iter.FlatMapIter.Insts.RayonIterParallelIterator,drive,bind_ok,bald_par.Items.mapRuns]
    erw [step]
    simp only [bind_ok]
  · change r'.items = _; rw [items,List.flatMap_def]

/-- The collected vector has the items. -/
theorem collects {Self Item : Type} {inst : rayon.iter.ParallelIterator Self Item} {i : Self} {xs : List Item} (h : ParLaws.Gives inst i xs) (fits : xs.length ≤ Std.Usize.max) :
    rayon.iter.ParallelIterator.collect.default inst (alloc.vec.Vec.Insts.RayonIterFromParallelIterator Item) i = ok (.from xs fits) := by
  obtain ⟨r,drive,rfl⟩ := h
  unfold rayon.iter.ParallelIterator.collect.default
  refine (Straight.pass drive _).trans ?_
  change bald_par.vec r.all = _
  unfold bald_par.vec
  rw [dite_eq_left fits]

/-- `collect` into a `Result`, if no item is an error. -/
theorem collects_good {Self Item E : Type} {inst : rayon.iter.ParallelIterator Self (core.result.Result Item E)} {i : Self} {xs : List Item}
    (h : ParLaws.Gives inst i (xs.map .Ok)) (room : xs.length ≤ Std.Usize.max) :
    ∃ v, rayon.iter.ParallelIterator.collect.default inst (core.result.Result.Insts.RayonIterFromParallelIteratorResult E (alloc.vec.Vec.Insts.RayonIterFromParallelIterator Item)) i =
      ok (.Ok v) ∧ v.val = xs := by
  obtain ⟨r,drive,all⟩ := h
  obtain ⟨r',step,items⟩ := ParLaws.mapRuns_ok (fun _ zs => ok (zs.filterMap fun | .Ok x => some x | .Err _ => none))
    (fun _ a b out h => ⟨_,_,rfl,rfl,by rw [ok.injEq] at h; rw [← h,List.filterMap_append]⟩) r.runs 0 _ rfl
  have got : r'.items = xs := by
    rw [items]
    have : r.runs.items = xs.map .Ok := all
    rw [this,List.filterMap_map]
    simp
  obtain ⟨v,make,is⟩ := ParLaws.vec_ok (xs := r'.items) (by rw [got]; exact room)
  refine ⟨v,?_,is.trans got⟩
  simp only [rayon.iter.ParallelIterator.collect.default,drive,bind_ok,core.result.Result.Insts.RayonIterFromParallelIteratorResult,all,List.filterMap_map]
  have none_ {γ : Type} (ys : List Item) : ys.filterMap (fun _ => (none : Option γ)) = [] := by simp
  simp only [Function.comp_def,none_,List.length_nil,List.getElem?_nil,List.head?_nil,bald_par.Items.mapRuns]
  refine (congrArg (fun m => (m >>= fun runs => ok (⟨r.par,runs⟩ : bald_par.Items Item)) >>= _) step).trans ?_
  refine (congrArg (fun m => m >>= _) (bind_ok _ _)).trans ((bind_ok _ _).trans ?_)
  exact (congrArg (fun m => m >>= fun all => ok (core.result.Result.Ok all)) make).trans (bind_ok _ _)

/-- Extending a vector by a vector. -/
theorem extends_ {T : Type} (v w : alloc.vec.Vec T) (room : v.val.length+w.val.length ≤ Std.Usize.max) :
    ∃ u, alloc.vec.Vec.extend (core.iter.traits.collect.IntoIteratorVec T) v w = ok u ∧ u.val = v.val++w.val :=
  ⟨alloc.vec.Vec.from (v.val++w.val) (by simpa using room),
    (Straight.pass rfl _).trans (alloc.vec.Vec.extend_run (core.iter.traits.iterator.Iterator.Yields.ofVec w) v (by simpa using room)),alloc.vec.Vec.from_val _ _⟩

/-- `ParPicks.picks_all`, the other way round: if each call returns, the whole does. -/
theorem picks_run {O T U F G : Type} {par : bald_par.Par} {items : Slice O} {fn : core.ops.function.Fn F (Std.Usize × O)
      (core.iter.adapters.filter_map.FilterMap (core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter T)) G)}
    {inner : core.ops.function.FnMut G (Std.Usize × T) (Option U)} {f : F} (part : O → Slice T) (g : Std.Usize → O → G) (value : Std.Usize → O → Std.Usize × T → Option U)
    (turn : ∀ o x, fn.call f (o,x) = ok ⟨⟨⟨part x,0⟩,0#usize⟩,g o x⟩)
    (calls : ∀ o x k y, items.val[o.val]? = some x → (part x).val[k.val]? = some y → inner.call_mut (g o x) (k,y) = ok (value o x (k,y),g o x))
    (few : (items.val.map fun x => (part x).val.length).sum ≤ Std.Usize.max) :
    ∃ v, rayon.iter.ParallelIterator.collect.default (rayon.iter.flat_map_iter.FlatMapIter.Insts.RayonIterParallelIterator
        (rayon.iter.enumerate.Enumerate.Insts.RayonIterParallelIteratorPairUsizeClause0_Clause0_Item
          (rayon.slice.Iter.Insts.RayonIterIndexedParallelIteratorSharedT O)) fn
        (core.iter.traits.collect.IntoIterator.Blanket (IteratorFilterMap (IteratorEnumerate (IteratorSliceIter T)) inner)))
      (alloc.vec.Vec.Insts.RayonIterFromParallelIterator U) ⟨⟨⟨par,items⟩⟩,f⟩ = ok v ∧ v.val.length ≤ (items.val.map fun x => (part x).val.length).sum := by
  choose ks yields are _ using fun x => PartialPicks.enumerated (part x) 0#usize _ rfl
  have sizes (x) : (ks x).length = (part x).val.length := by
    obtain ⟨zs,run,same_,_⟩ := PartialPicks.numbered (part x) 0#usize _ rfl
    have : ks x = zs := by
      have a := (yields x).contents []
      have b := run.contents []
      simpa using a.symm.trans b
    rw [this]; simpa using congrArg List.length same_
  have room := items.property
  obtain ⟨ys,num,at_,places⟩ := ParLaws.numbered_ok items.val 0 (by omega)
  have len : ys.length = items.val.length := by rw [← at_,List.length_map]
  have member (p) (m : p ∈ ys) : items.val[p.1.val]? = some p.2 := by
    obtain ⟨n,hn,rfl⟩ := List.mem_iff_getElem.mp m
    have first : ys[n].1.val = n := by
      have := congrArg (·[n]?) places
      simpa [hn,show n < items.val.length by omega] using this
    rw [first,← at_]; simp [hn]
  have gives := flat_gives (fn := fn) (f := f) (into := core.iter.traits.collect.IntoIterator.Blanket (IteratorFilterMap (IteratorEnumerate (IteratorSliceIter T)) inner))
    (ParLaws.gives_enumerate (ParLaws.gives_iter par items) num) (fun p => (ks p.2).filterMap (value p.1 p.2)) (fun p m =>
      ⟨_,_,turn p.1 p.2,rfl,(yields p.2).filterMap inner (g p.1 p.2) (value p.1 p.2) fun q mq => calls _ _ _ _ (member p m) (are _ q mq)⟩)
  have short : (ys.flatMap fun p => (ks p.2).filterMap (value p.1 p.2)).length ≤ (items.val.map fun x => (part x).val.length).sum := by
    rw [List.length_flatMap,← at_,List.map_map]
    refine List.sum_le_sum fun p _ => ?_
    exact Nat.le_trans (List.length_filterMap_le ..) (Nat.le_of_eq (sizes _))
  exact ⟨_,collects gives (Nat.le_trans short few),by simpa using short⟩
end ParFlat
