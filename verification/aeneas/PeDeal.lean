import PeGnuImportOrder
import StableLists
import PartialLoop
import SliceParts

/-! GNU mode sorts the import descriptors, which have one size. See clanker-docs/pe-link-claim.md. -/
open Aeneas Aeneas.Std Result core.iter.traits.iterator bald_pe_gnu_import_order PartialLoop
namespace PeDeal

private theorem zipped {I J α β : Type} {it : Iterator I α} {jt : Iterator J β} {i : I} {xs : List α} (h : it.Yields i xs) :
    ∀ {j : J} {ys : List β}, jt.Yields j ys → (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair it jt).Yields ⟨i,j⟩ (xs.zip ys) := by
  induction h with
  | @nil s t stop =>
    intro j ys _
    refine .nil (t := ⟨t,j⟩) ?_
    simp [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,stop]
  | @cons s t x xs step _ ih =>
    intro j ys k
    cases k with
    | @nil _ u stop =>
      refine .nil (t := ⟨t,u⟩) ?_
      simp [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,step,stop]
    | @cons _ u y ys step' rest =>
      refine .cons (t := ⟨t,u⟩) ?_ (ih rest)
      simp [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,step,step']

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
  refine Gives.step fun m h7 => ?_
  obtain rfl := SliceParts.ok_same (show ok (⟨⟨⟨out⟩,⟨s3⟩⟩,()⟩ : core.iter.adapters.map.Map (core.iter.adapters.zip.Zip (alloc.vec.Vec (K × T)) (alloc.vec.Vec Std.U64)) Unit) = ok m from h7)
  intro r h8
  have things_ : out.val.Perm things.val := sorted_ ▸ StableLists.perm _
  have len : out.val.length = s3.val.length := by rw [things_.length_eq,places_.length_eq,as_many]
  have front : (out.val.zip s3.val).map (·.1) = out.val := List.map_fst_zip (by omega)
  have back : (out.val.zip s3.val).map (·.2) = s3.val := List.map_snd_zip (by omega)
  have yields := (zipped (Iterator.Yields.ofVec ⟨out⟩) (Iterator.Yields.ofVec ⟨s3⟩)).map (deal.closure_1.Insts.CoreOpsFunctionFnMutTuplePairPairU64PairTU64 T ord) () (fun p => (p.1.2,p.2)) fun _ _ => rfl
  obtain ⟨v,run',is⟩ := yields.collect (by
    have := out.property
    simp only [List.length_map,List.length_zip]
    exact Nat.le_trans (Nat.min_le_left _ _) this)
  obtain rfl := SliceParts.ok_same (run'.symm.trans h8)
  rw [show v.val = (out.val.zip s3.val).map fun p => (p.1.2,p.2) from is]
  constructor
  · rw [List.map_map,show ((·.1) ∘ fun p : (K × T) × Std.U64 => (p.1.2,p.2)) = (·.2) ∘ (·.1) from rfl,← List.map_map,front]
    exact things_.map _
  · rw [List.map_map,show ((·.2) ∘ fun p : (K × T) × Std.U64 => (p.1.2,p.2)) = (·.2) from rfl,back]
    exact places_

#print axioms deal_ok
end PeDeal
