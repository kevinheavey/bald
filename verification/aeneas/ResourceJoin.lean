import PeResources
import YieldLoop

/-! `coff::object` joins the resources of all inputs. It gives them to the merge in order, each with what its input has, and prints a message for each clash. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_resources bald_pe_resource_values
open PartialLoop (Gives)
namespace ResourceJoin
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Resource := bald_pe_resources_read.Resource
abbrev Resources := alloc.vec.Vec Resource

/-- The resource `r` of input `k`, as the merge gets it. -/
def piece (k : Std.Usize) (r : Resource) : merge.Piece := ⟨r.typ,r.name,r.language,r.data,r.codepage,k⟩

/-- All resources, by input. -/
def gathered (xs : List (Std.Usize × Resources)) : List merge.Piece := xs.flatMap fun x => x.2.val.map (piece x.1)

abbrev Source := String × Resources

theorem pieces_run {s : Slice Source} {xs : List (Std.Usize × Source)}
    (h : (core.iter.traits.iterator.IteratorEnumerate (core.iter.traits.iterator.IteratorSliceIter Source)).Yields ⟨⟨s,0⟩,0#usize⟩ xs) {none_ : alloc.vec.Vec merge.Piece}
    (empty : none_.val = []) :
    Gives (resources.coff.object_loop0_loop0 ⟨⟨s,0⟩,0#usize⟩ none_) fun p => p.val = gathered (xs.map fun x => (x.1,x.2.2)) := by
  unfold resources.coff.object_loop0_loop0
  refine YieldLoop.ordered h (fun i a => (i,a)) (fun before p => p.val = gathered (before.map fun x => (x.1,x.2.2))) ?_ ?_ (by rw [empty]; rfl)
  · rintro i j ⟨k,n,r⟩ p before rest next whole inv
    dsimp only
    unfold resources.coff.object_loop0_loop0.body
    have next : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter Source) i = ok (some (k,n,r),j) := next
    simp only [next,bind_ok,bind_tc_ok,uncurry_apply_pair]
    refine Gives.step fun it hi => Gives.step fun m hm => Gives.step fun p' hp => Gives.ret ⟨p',rfl,?_⟩
    have hi : it = ⟨r.deref,0⟩ := by simpa [core.slice.Slice.iter] using hi.symm
    subst hi
    have hm : m = ⟨⟨r.deref,0⟩,k⟩ := by simpa [core.iter.traits.iterator.Iterator.map.default] using hm.symm
    subst hm
    have yields := (core.iter.traits.iterator.Iterator.Yields.ofSlice r.deref 0).map (F := resources.coff.object.closure_2) (U := merge.Piece)
      resources.coff.object.closure_2.Insts.CoreOpsFunctionFnMutTupleShared2ResourcePiece k (piece k) fun x _ => rfl
    rw [YieldLoop.extended_by yields p rfl p' hp,inv]
    simp [gathered,alloc.vec.Vec.deref]
  · intro i j p next inv
    dsimp only
    unfold resources.coff.object_loop0_loop0.body
    have next : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter Source) i = ok (none,j) := next
    simp only [next,bind_ok,bind_tc_ok,uncurry_apply_pair]
    exact Gives.ret inv

/-- One message for each clash. -/
theorem messages_run {v : alloc.vec.Vec (Std.Usize × Std.Usize)} {messages : alloc.vec.Vec String} {sources pieces} :
    Gives (resources.coff.object_loop0_loop1 v messages sources pieces) fun m => m.val.length = messages.val.length+v.val.length := by
  unfold resources.coff.object_loop0_loop1
  refine YieldLoop.ordered (core.iter.traits.iterator.Iterator.Yields.ofVec v) (fun i a => (i,a)) (fun before m => m.val.length = messages.val.length+before.length) ?_ ?_ (by simp)
  · rintro i j ⟨later,first⟩ m before rest next whole inv
    dsimp only
    unfold resources.coff.object_loop0_loop1.body
    have next : alloc.vec.into_iter.IteratorIntoIter.next i = ok (some (later,first),j) := next
    simp only [next,bind_ok,bind_tc_ok,uncurry_apply_pair]
    iterate 14 refine Gives.step fun _ _ => ?_
    refine Gives.step fun m' hm => Gives.ret ⟨m',rfl,?_⟩
    rw [PartialLoop.pushed m' hm]
    simp only [List.length_append,List.length_singleton] at inv ⊢
    omega
  · intro i j m next inv
    dsimp only
    unfold resources.coff.object_loop0_loop1.body
    have next : alloc.vec.into_iter.IteratorIntoIter.next i = ok (none,j) := next
    simp only [next,bind_ok,bind_tc_ok,uncurry_apply_pair]
    exact Gives.ret inv

private def before2 (a b : Std.Usize × Std.Usize) : Bool := decide (a.1.val < b.1.val ∨ a.1.val = b.1.val ∧ a.2.val < b.2.val)

private theorem order2 : core.slice.Slice.SortOrder (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize) before2 := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨a,b⟩ ⟨x,y⟩
    have part (x y : Std.Usize) : core.cmp.impls.PartialOrdUsize.partial_cmp x y = some (compare x.val y.val) := rfl
    show core.cmp.PartialOrd.lt_body (core.tuple.PartialOrdPair.partial_cmp core.cmp.OrdUsize.partialOrdInst core.cmp.OrdUsize.partialOrdInst)
      (a,b) (x,y) = _
    simp only [core.cmp.PartialOrd.lt_body,core.tuple.PartialOrdPair.partial_cmp,before2,liftFun2,lift,part,bind_ok,bind_tc_ok]
    rcases Nat.lt_trichotomy a.val x.val with h | h | h
    · simp [Nat.compare_eq_lt.mpr h,h]
    · rcases Nat.lt_trichotomy b.val y.val with k | k | k
      · simp [Nat.compare_eq_eq.mpr h,Nat.compare_eq_lt.mpr k,h,k]
      · simp [Nat.compare_eq_eq.mpr h,Nat.compare_eq_eq.mpr k,h,k]
      · simp [Nat.compare_eq_eq.mpr h,Nat.compare_eq_gt.mpr k,h,show ¬ b.val < y.val by omega]
    · simp [Nat.compare_eq_gt.mpr h,show ¬ a.val < x.val by omega,show ¬ a.val = x.val by omega]
  · intro a b h; simp only [before2,decide_eq_true_eq,decide_eq_false_iff_not] at *; omega
  · intro a b c h g; simp only [before2,decide_eq_false_iff_not] at *; omega

/-- **What the merge gets and what becomes of it.** `read` has the resources of each `.res` file. Those of the objects come after them. -/
structure Joined (inputs : List (alloc.vec.Vec Std.U8)) (objects : List Source) (machine : Std.U16) (time : Std.U32) (rules : merge.Rules)
    (old new : alloc.vec.Vec String) (out : alloc.vec.Vec Std.U8) : Prop where
  is : ∃ read : List Resources, List.Forall₂ (fun b r => bald_pe_resources_read.res_resources b.deref = ok (some r)) inputs read ∧
    ∃ numbers : List Std.Usize, numbers.map (·.val) = List.range (read.length+objects.length) ∧
    ∃ (pieces : alloc.vec.Vec merge.Piece) (merged : merge.Merged) (tree : alloc.vec.Vec Std.U8) (relocations : alloc.vec.Vec Std.Usize),
      pieces.val = gathered (numbers.zip (read ++ objects.map (·.2))) ∧ merge.merge pieces.deref rules = ok merged ∧
      merged.tree = some (tree,relocations) ∧ object.wrap tree.deref relocations.deref machine time = ok (some out) ∧
      -- A message for each clash.
      new.val.length = old.val.length+merged.clashes.val.length+(if merged.manifests.isSome then 1 else 0)

theorem joined {inputs : Slice (alloc.vec.Vec Std.U8)} {names : Slice std.path.PathBuf} {objects : alloc.vec.Vec Source} {machine : Std.U16} {time : Std.U32}
    {mingw gnu : Bool} {old new : alloc.vec.Vec String} {out : alloc.vec.Vec Std.U8}
    (run : resources.coff.object inputs names objects machine time (mingw,gnu) old = ok (some out,new)) :
    Joined inputs.val objects.val machine time ⟨gnu,mingw⟩ old new out := by
  unfold resources.coff.object at run
  suffices Gives (resources.coff.object inputs names objects machine time (mingw,gnu) old) fun r => ∀ out, r.1 = some out →
      Joined inputs.val objects.val machine time ⟨gnu,mingw⟩ old r.2 out from this _ run out rfl
  clear run
  unfold resources.coff.object
  dsimp only
  refine Gives.step fun _ _ => Gives.step fun it hi => Gives.step fun en he => ?_
  have hi : it = ⟨inputs,0⟩ := by simpa [core.slice.Slice.iter] using hi.symm
  subst hi
  have he : en = ⟨⟨inputs,0⟩,0#usize⟩ := by
    simpa [core.iter.traits.iterator.Iterator.enumerate.trait_default,core.iter.traits.iterator.Iterator.enumerate.default] using he.symm
  subst he
  unfold resources.coff.object_loop0
  obtain ⟨xs,yields,are,_⟩ := YieldLoop.numbered inputs
  refine YieldLoop.ordered yields (fun i a => (i,a)) (fun before (sources : alloc.vec.Vec Source) =>
    List.Forall₂ (fun b r => bald_pe_resources_read.res_resources b.deref = ok (some r)) (before.map (·.2)) (sources.val.map (·.2))) ?_ ?_ (by simp [alloc.vec.Vec.with_capacity])
  · rintro i j ⟨k,b⟩ sources before rest next whole inv
    dsimp only
    unfold resources.coff.object_loop0.body
    have next : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter (alloc.vec.Vec Std.U8)) i = ok (some (k,b),j) := next
    simp only [next,bind_ok,bind_tc_ok,uncurry_apply_pair]
    refine Gives.step fun _ _ => Gives.step fun n _ => Gives.step fun o ho => ?_
    cases o with
    | none =>
      simp only [core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok,bind_tc_ok]
      exact Gives.ret (by simp)
    | some r =>
      simp only [core.option.Try.branch,bind_ok,bind_tc_ok]
      refine Gives.step fun s' hs => Gives.ret ⟨s',rfl,?_⟩
      rw [PartialLoop.pushed s' hs,List.map_append,List.map_append]
      exact List.rel_append inv (.cons ho .nil)
  · intro i j sources next inv
    dsimp only
    unfold resources.coff.object_loop0.body
    have next : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter (alloc.vec.Vec Std.U8)) i = ok (none,j) := next
    simp only [next,bind_ok,bind_tc_ok,uncurry_apply_pair]
    rw [are] at inv
    refine Gives.step fun all ha => Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ _ => ?_
    have ha := YieldLoop.extended _ _ all ha
    refine Gives.step fun it hi => Gives.step fun en he => ?_
    have hi : it = ⟨all.deref,0⟩ := by simpa [core.slice.Slice.iter] using hi.symm
    subst hi
    have he : en = ⟨⟨all.deref,0⟩,0#usize⟩ := by
      simpa [core.iter.traits.iterator.Iterator.enumerate.trait_default,core.iter.traits.iterator.Iterator.enumerate.default] using he.symm
    subst he
    obtain ⟨ys,yields,are',at_⟩ := YieldLoop.numbered_at all.deref
    refine Gives.step fun pieces hp => ?_
    have hp := pieces_run yields rfl pieces hp
    refine Gives.step fun merged hm => ?_
    simp only [lift,bind_ok,bind_tc_ok,uncurry_apply_pair]
    refine Gives.step fun sorted hs => Gives.step fun v hv => ?_
    obtain ⟨sorted',run',perm,_⟩ := Straight.result (core.slice.Slice.sort_unstable.spec _ merged.clashes.slice _ order2)
    have same : sorted = sorted' := YieldLoop.same_value (hs.symm.trans run')
    subst same
    have hv := YieldLoop.same_value (show ok _ = _ from hv)
    refine Gives.step fun messages hm' => ?_
    have hm' : messages.val.length = old.val.length+merged.clashes.val.length := by
      subst hv
      have := messages_run (v := ⟨sorted⟩) messages hm'
      have len : sorted.val.length = merged.clashes.val.length := perm.length_eq
      rw [this]; exact congrArg (old.val.length+·) len
    refine Gives.step fun new hn => ?_
    have hn : new.val.length = messages.val.length+(if merged.manifests.isSome then 1 else 0) := by
      revert new
      change Gives _ _
      cases merged.manifests with
      | none => exact Gives.ret (by simp)
      | some p =>
        dsimp only
        iterate 11 refine Gives.step fun _ _ => ?_
        exact PartialLoop.pushed.imp fun m h => by rw [h]; simp
    cases tree : merged.tree with
    | none =>
      simp only [core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok,bind_tc_ok]
      exact Gives.ret (by simp)
    | some t =>
      obtain ⟨t,rel⟩ := t
      simp only [core.option.Try.branch,bind_ok,bind_tc_ok]
      refine Gives.step fun o ho => Gives.ret fun out e => ?_
      dsimp only at e
      subst e
      have len := List.Forall₂.length_eq inv
      have order : (ys.map (·.1)).map (·.val) = List.range ys.length := by
        refine List.ext_getElem (by simp) fun n h _ => ?_
        have lt : n < ys.length := by simpa using h
        have := at_ (ys.take n) ys[n] (ys.drop (n+1)) (by simp)
        simp only [List.getElem_map,List.getElem_range,this,List.length_take]; omega
      have snd : ys.map (·.2) = sources.val ++ objects.val := are'.trans ((by simp [alloc.vec.Vec.deref] : all.deref.val = all.val).trans ha)
      refine ⟨⟨sources.val.map (·.2),inv,ys.map (·.1),?_,pieces,merged,t,rel,?_,hm,tree,ho,by rw [hn,hm']⟩⟩
      · rw [order,List.length_map,← List.length_append,← snd,List.length_map]
      · rw [show pieces.val = _ from hp,← List.map_append,← snd,List.map_map,List.zip_map']
        rfl

#print axioms pieces_run
#print axioms joined
end ResourceJoin
