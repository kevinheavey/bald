import PeGnuImportOrder
import StableLists
import PartialLoop
import SliceParts

/-! GNU mode sorts the import descriptors, which have one size. See clanker-docs/pe-link-claim.md. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_gnu_import_order PartialLoop
namespace PeDeal

/-- What a vector gives next: its first item, and the rest. -/
private theorem next_ok {α : Type} (v : alloc.vec.Vec α) : Gives (alloc.vec.into_iter.IteratorIntoIter.next v) fun r =>
    (r.1 = none ∧ v.val = []) ∨ ∃ a rest, r.1 = some a ∧ v.val = a :: rest ∧ (show alloc.vec.Vec α from r.2).val = rest := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split
  · rename_i none_
    exact Gives.ret (.inl ⟨rfl,none_⟩)
  · rename_i a rest some_
    exact Gives.ret (.inr ⟨a,rest,rfl,some_,by simp⟩)

/-- What both give next: a pair, until one has no more. -/
private theorem pair_ok {α β : Type} (a : alloc.vec.Vec α) (b : alloc.vec.Vec β) : Gives (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
      (core.iter.traits.iterator.IteratorVecIntoIter α) (core.iter.traits.iterator.IteratorVecIntoIter β) ⟨a,b⟩) fun r =>
    (r.1 = none ∧ a.val.zip b.val = []) ∨ ∃ x y, r.1 = some (x,y) ∧ a.val.zip b.val = (x,y) :: (show alloc.vec.Vec α from r.2.fst).val.zip (show alloc.vec.Vec β from r.2.snd).val := by
  unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
  refine Gives.step (m := alloc.vec.into_iter.IteratorIntoIter.next a) fun ⟨oa,a'⟩ ha => ?_
  rcases next_ok a _ ha with ⟨e,none_⟩ | ⟨x,rest,e,all,left⟩
  · obtain rfl : oa = none := e
    exact Gives.ret (.inl ⟨rfl,by simp [none_]⟩)
  · obtain rfl : oa = some x := e
    refine Gives.step (m := alloc.vec.into_iter.IteratorIntoIter.next b) fun ⟨ob,b'⟩ hb => ?_
    rcases next_ok b _ hb with ⟨e,none_⟩ | ⟨y,rest',e,all',left'⟩
    · obtain rfl : ob = none := e
      exact Gives.ret (.inl ⟨rfl,by simp [none_]⟩)
    · obtain rfl : ob = some y := e
      refine Gives.ret (.inr ⟨x,y,rfl,?_⟩)
      rw [all,all',List.zip_cons_cons]
      exact congrArg _ (congrArg₂ List.zip left.symm left'.symm)

private theorem zipped {K T : Type} (things : alloc.vec.Vec (K × T)) (places : alloc.vec.Vec Std.U64) (dealt : alloc.vec.Vec (T × Std.U64)) :
    Gives (deal_loop ⟨things,places⟩ dealt) fun r => r.val = dealt.val ++ (things.val.zip places.val).map fun p => (p.1.2,p.2) := by
  unfold deal_loop
  refine Gives.loops (fun x : core.iter.adapters.zip.Zip (alloc.vec.Vec (K × T)) (alloc.vec.Vec Std.U64) × alloc.vec.Vec (T × Std.U64) =>
    x.2.val ++ (x.1.fst.val.zip x.1.snd.val).map (fun p => (p.1.2,p.2)) = dealt.val ++ (things.val.zip places.val).map fun p => (p.1.2,p.2)) ?_ rfl
  intro ⟨⟨a,b⟩,acc⟩ inv
  unfold deal_loop.body
  refine Gives.step fun ⟨o,it⟩ h => ?_
  rcases pair_ok a b _ h with ⟨e,none_⟩ | ⟨⟨k,t⟩,place,e,all⟩
  · obtain rfl : o = none := e
    exact Gives.ret (by rw [← inv,none_]; simp)
  · obtain rfl : o = some ((k,t),place) := e
    refine Gives.step fun acc' h2 => Gives.ret ?_
    dsimp only
    rw [pushed _ h2,← inv,all]
    simp

/-- **The things and the places stay the same,** only who has which changes. As the descriptors have one size, this is `Packed.Step.exchange`. -/
theorem deal_ok {K T : Type} (ord : core.cmp.Ord K) (cmp : K → K → Ordering) [Std.TransCmp cmp] (is : ∀ a b, ord.cmp a b = ok (cmp a b))
    (things : alloc.vec.Vec (K × T)) (places : alloc.vec.Vec Std.U64) (as_many : things.val.length = places.val.length) :
    Gives (deal ord things places) fun r => (r.val.map (·.1)).Perm (things.val.map (·.2)) ∧ (r.val.map (·.2)).Perm places.val := by
  unfold deal
  refine Gives.step (m := lift (alloc.vec.Vec.deref_mut things)) fun ⟨s,back⟩ h1 => ?_
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (SliceParts.ok_same h1)
  refine Gives.step fun s1 h2 => ?_
  have : Std.TransCmp fun a b : K × T => cmp a.1 b.1 :=
    { eq_swap := Std.OrientedCmp.eq_swap (cmp := cmp), isLE_trans := Std.TransCmp.isLE_trans (cmp := cmp) }
  obtain ⟨out,run,sorted_⟩ := StableLists.stable_ok (s := things.slice) (cmp := fun a b : K × T => cmp a.1 b.1)
    (c := fun a b => do let (o,_) ← (deal.closure.Insts.CoreOpsFunctionFnMutPairShared0PairShared1PairOrdering T ord).call_mut () (a,b); ok o) fun a _ b _ => by
      change (do let (o,_) ← (do let o ← ord.cmp a.1 b.1; ok (o,())); ok o) = _
      rw [is]
      simp only [bind_tc_ok]
  obtain rfl := SliceParts.ok_same (run.symm.trans h2)
  refine Gives.step (m := lift (alloc.vec.Vec.deref_mut places)) fun ⟨s2,back1⟩ h3 => ?_
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (SliceParts.ok_same h3)
  refine Gives.step fun s3 h4 => ?_
  have places_ : s3.val.Perm places.val := by
    obtain rfl := SliceParts.ok_same h4
    rw [Slice.from_val]
    exact List.mergeSort_perm places.slice.val _
  refine Gives.step fun ii h5 => Gives.step fun iter h6 => ?_
  obtain rfl := SliceParts.ok_same (show ok (⟨out⟩ : alloc.vec.Vec (K × T)) = ok ii from h5)
  obtain rfl := SliceParts.ok_same (show ok (⟨⟨out⟩,⟨s3⟩⟩ : core.iter.adapters.zip.Zip (alloc.vec.Vec (K × T)) (alloc.vec.Vec Std.U64)) = ok iter from (Straight.pass (x := (⟨s3⟩ : alloc.vec.Vec Std.U64)) rfl _).symm.trans h6)
  intro r h7
  have all := zipped _ _ _ r h7
  have things_ : out.val.Perm things.val := sorted_ ▸ StableLists.perm _
  have len : out.val.length = s3.val.length := by rw [things_.length_eq,places_.length_eq,as_many]
  have front : (out.val.zip s3.val).map (·.1) = out.val := List.map_fst_zip (by omega)
  have back : (out.val.zip s3.val).map (·.2) = s3.val := List.map_snd_zip (by omega)
  rw [show r.val = (out.val.zip s3.val).map fun p => (p.1.2,p.2) from all.trans (List.nil_append _)]
  constructor
  · rw [List.map_map,show ((·.1) ∘ fun p : (K × T) × Std.U64 => (p.1.2,p.2)) = (·.2) ∘ (·.1) from rfl,← List.map_map,front]
    exact things_.map _
  · rw [List.map_map,show ((·.2) ∘ fun p : (K × T) × Std.U64 => (p.1.2,p.2)) = (·.2) from rfl,back]
    exact places_

#print axioms deal_ok
end PeDeal
