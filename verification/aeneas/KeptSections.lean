import PePlacements
import Straight
import LowestBit

/-! **The sections that the image keeps.** `Placements::kept` goes through the bits of an object's sections and through the stored places side by side.
See clanker-docs/pe-link-claim.md. -/
open Aeneas Aeneas.Std Result bald_pe_placements LowestBit
open core.iter.traits.iterator
open bald_pe_write_plan (Placement)
namespace KeptSections
-- Each step below is needed in only one of the two overflow modes.
set_option linter.unusedSimpArgs false

private theorem step {α β : Type} {x : Result α} {a : α} {f : α → Result β} {y : Result β} (h : x = ok a) (rest : f a = y) : Std.bind x f = y := by
  rw [h,bind_ok,rest]

/-! ## Iterators -/
section
variable {I J T U : Type}

/-- Two iterators side by side end with the shorter one. -/
theorem zipped {it : Iterator I T} {jt : Iterator J U} {i : I} {xs : List T} (left : it.Yields i xs) : ∀ {j : J} {ys : List U}, jt.Yields j ys →
    (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair it jt).Yields ⟨i,j⟩ (xs.zip ys) := by
  induction left with
  | @nil s t stop =>
    intro j ys _
    refine .nil (t := ⟨t,j⟩) ?_
    simp [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,stop]
  | @cons s t x xs step _ ih =>
    intro j ys right
    cases right with
    | @nil _ u stop =>
      refine .nil (t := ⟨t,u⟩) ?_
      simp [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,step,stop]
    | @cons _ u y ys step' rest =>
      refine .cons (t := ⟨t,u⟩) ?_ (ih rest)
      simp [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,step,step']

/-- One iterator after another. -/
theorem flattened {A F V : Type} {it : Iterator I A} {into : core.iter.traits.collect.IntoIterator V U J} {fn : core.ops.function.FnMut F A V} {f : F} {g : A → List U}
    {i : I} {all : List A} (outer : it.Yields i all) (each : ∀ a ∈ all, ∃ v j, fn.call_mut f a = ok (v,f) ∧ into.into_iter v = ok j ∧ into.iteratorInst.Yields j (g a)) :
    (IteratorFlatMap it into fn).Yields ⟨some i,f,none⟩ (all.flatMap g) := by
  induction outer with
  | nil stop => exact .nil (core.iter.adapters.flatten.FlatMap.finish it into fn _ _ f stop)
  | @cons s t a rest_ step _ ih =>
    obtain ⟨v,j,call,start,inner⟩ := each a (.head _)
    have rest := ih fun b mem => each b (.tail _ mem)
    rw [List.flatMap_cons]
    refine Iterator.Yields.same (i := (⟨some t,f,some j⟩ : core.iter.adapters.flatten.FlatMap I V F U J)) ?_ (core.iter.adapters.flatten.FlatMap.mapNext it into fn _ _ f f a v j step call start)
    clear start call
    generalize g a = ys at inner
    induction inner with
    | nil stop => exact rest.same (core.iter.adapters.flatten.FlatMap.skipEmpty it into fn _ f _ _ stop)
    | cons step _ ih => exact .cons (core.iter.adapters.flatten.FlatMap.yieldItem it into fn _ f _ _ _ step) ih

/-- The items of a slice with their numbers. -/
theorem numbered (s : Slice T) : ∃ xs : List (Std.Usize × T), (IteratorEnumerate (IteratorSliceIter T)).Yields ⟨⟨s,0⟩,0#usize⟩ xs ∧ xs.map (fun x => (x.2,x.1.val)) = s.val.zipIdx := by
  have go : ∀ (l : List T) (k : Nat) (n : Std.Usize), s.val.drop k = l → n.val = k →
      ∃ xs : List (Std.Usize × T), (IteratorEnumerate (IteratorSliceIter T)).Yields ⟨⟨s,k⟩,n⟩ xs ∧ xs.map (fun x => (x.2,x.1.val)) = l.zipIdx k := by
    intro l
    induction l with
    | nil =>
      intro k n left_ _
      have last : ¬ k < s.val.length := by have := List.drop_eq_nil_iff.mp left_; omega
      exact ⟨[],.nil (t := ⟨⟨s,k⟩,n⟩) (by simp [core.iter.adapters.enumerate.IteratorEnumerate.next,core.slice.iter.IteratorSliceIter.next,last]),rfl⟩
    | cons a l ih =>
      intro k n left_ is
      have lt : k < s.val.length := by
        by_contra h
        rw [List.drop_eq_nil_of_le (by omega)] at left_; cases left_
      rw [List.drop_eq_getElem_cons lt] at left_
      obtain ⟨rfl,tail_⟩ := List.cons.inj left_
      obtain ⟨m,up,_,next⟩ := Straight.plusSize n 1#usize (by have := s.property; scalar_tac)
      obtain ⟨xs,reads,same⟩ := ih (k+1) m tail_ (by scalar_tac)
      refine ⟨(n,s.val[k])::xs,.cons (t := ⟨⟨s,k+1⟩,m⟩) ?_ reads,by simp only [List.map_cons,same,is,List.zipIdx_cons]⟩
      simp [core.iter.adapters.enumerate.IteratorEnumerate.next,core.slice.iter.IteratorSliceIter.next,lt,up]
      rfl
  simpa using go s.val 0 0#usize (by simp) rfl
end

/-! ## The sections -/

/-- The number of the section of bit `z` in block `n`. -/
def number (n : Std.Usize) (z : Nat) : Std.Usize := ⟨BitVec.ofNat _ (64*n.val+z)⟩

theorem number_is {n : Std.Usize} {z : Nat} (room : 64*n.val+z ≤ Std.Usize.max) : (number n z).val = 64*n.val+z := by
  show (BitVec.ofNat _ (64*n.val+z)).toNat = _
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by scalar_tac)

/-- The bits of a block that are still to come: none if there are no more. -/
def ahead (b : Std.U64) : Option Std.U64 := if b = 0#u64 then none else some b

private theorem filtered {P : Type} (pred : core.ops.function.FnOnce P Std.U64 Bool) (p : P) (b : Std.U64) (test : pred.call_once p b = ok (b != 0#u64)) :
    core.option.Option.filter pred (some b) p = ok (ahead b) := by
  unfold core.option.Option.filter ahead
  simp only [test,bind_ok]
  by_cases h : b = 0#u64 <;> simp [h]

abbrev Bits := IteratorMap (core.iter.sources.successors.Successors.Insts.CoreIterTraitsIteratorIterator Slots.sections.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared2U64OptionU64)
  Slots.sections.closure.closure_2.Insts.CoreOpsFunctionFnMutTupleU64Usize

/-- The sections of one block, lowest first. -/
theorem block (n : Std.Usize) (room : 64*n.val+63 ≤ Std.Usize.max) : ∀ (k : Nat) (b : Std.U64), (ones b.val).length = k → Bits.Yields ⟨(ahead b,()),n⟩ ((ones b.val).map (number n)) := by
  intro k
  induction k with
  | zero =>
    intro b none_
    have : b = 0#u64 := by
      by_contra h
      obtain ⟨z,_,small,top,low,c,_,_,less⟩ := lowest b (fun e => h (UScalar.eq_of_val_eq (by simpa using e)))
      rw [ones_step small top low less] at none_
      cases none_
    subst this
    rw [show ones (0#u64 : Std.U64).val = [] from ones_none]
    exact .nil (t := ⟨(none,()),n⟩) (by simp [ahead,core.iter.sources.successors.Successors.Insts.CoreIterTraitsIteratorIterator.next,core.iter.adapters.map.Map.next]; rfl)
  | succ k ih =>
    intro b many
    have some_ : b ≠ 0#u64 := by rintro rfl; rw [show ones (0#u64 : Std.U64).val = [] from ones_none] at many; cases many
    obtain ⟨z,at_,small,top,low,c,_,sub,less⟩ := lowest b (fun e => some_ (UScalar.eq_of_val_eq (by simpa using e)))
    rw [ones_step small top low less] at many ⊢
    have rest := ih (b &&& c) (by simpa using many)
    refine .cons (t := ⟨(ahead (b &&& c),()),n⟩) ?_ rest
    have turn : Slots.sections.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared2U64OptionU64.call_mut () b = ok (ahead (b &&& c),()) := by
      unfold Slots.sections.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared2U64OptionU64.call_mut Slots.sections.closure.closure.Insts.CoreOpsFunctionFnTupleShared2U64OptionU64.call
      simp only [lift,bind_ok,show core.num.U64.wrapping_sub b 1#u64 = c from sub]
      rw [filtered _ _ _ rfl,bind_ok]
    have named : Slots.sections.closure.closure_2.Insts.CoreOpsFunctionFnMutTupleU64Usize.call_mut n b = ok (number n z,n) := by
      obtain ⟨a,mul,mul',av⟩ := Straight.timesSize n 64#usize (by scalar_tac)
      obtain ⟨d,add,add',dv⟩ := Straight.plusSize a (UScalar.cast .Usize (core.num.U64.trailing_zeros b)) (by rw [av,at_]; scalar_tac)
      have : d = number n z := UScalar.eq_of_val_eq (by rw [dv,av,at_,number_is (by omega)]; scalar_tac)
      unfold Slots.sections.closure.closure_2.Insts.CoreOpsFunctionFnMutTupleU64Usize.call_mut
      simp [lift,mul,mul',add,add',this]
    simp [ahead,some_,core.iter.sources.successors.Successors.Insts.CoreIterTraitsIteratorIterator.next,core.iter.adapters.map.Map.next,turn]
    exact step named rfl

/-- The numbers of the sections with a place, ascending. -/
def sections (blocks : List (Std.U64 × Std.U32)) : List Nat := blocks.zipIdx.flatMap fun x => (ones x.1.1.val).map (64*x.2+·)

/-- They are the sections whose bit is set. -/
theorem mem_sections {blocks : List (Std.U64 × Std.U32)} {n : Nat} : n ∈ sections blocks ↔ ∃ b, blocks[n/64]? = some b ∧ b.1.val.testBit (n%64) = true := by
  unfold sections ones
  simp only [List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range]
  constructor
  · rintro ⟨⟨b,k⟩,mem,z,⟨small,set⟩,rfl⟩
    have := List.mem_zipIdx_iff_getElem?.mp mem
    exact ⟨b,by rw [show (64*k+z)/64 = k by omega]; exact this,by rw [show (64*k+z)%64 = z by omega]; exact set⟩
  · rintro ⟨b,at_,set⟩
    exact ⟨(b,n/64),List.mem_zipIdx_iff_getElem?.mpr at_,n%64,⟨Nat.mod_lt _ (by decide),set⟩,Nat.div_add_mod n 64⟩

/-- No section comes twice, since they ascend. -/
theorem sections_ascend (blocks : List (Std.U64 × Std.U32)) : (sections blocks).Pairwise (· < ·) := by
  unfold sections
  rw [List.pairwise_flatMap]
  constructor
  · intro x _
    rw [List.pairwise_map]
    exact ((List.pairwise_lt_range (n := 64)).filter _).imp (by intros; omega)
  · refine List.Pairwise.imp (R := fun a b => a.2 < b.2) ?_ ?_
    · intro a b lt x hx y hy
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
      have := List.mem_range.mp (List.mem_filter.mp hu).1
      omega
    · rw [← List.pairwise_map (f := Prod.snd) (R := (· < ·)),List.zipIdx_map_snd]
      exact List.pairwise_lt_range'

open Classical in
/-- **The iterator gives the sections that the image keeps,** in order, each with its place. `sections` has the number of each section with a place, in the order
of the places. The program can't have so many blocks that a section's number is too large. -/
theorem kept_gives (p : Placements) (room : 64*p.slots.blocks.val.length ≤ Std.Usize.max) : ∃ it pairs, p.kept = ok it ∧
    (IteratorFilter (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair
      (IteratorFlatMap (IteratorEnumerate (IteratorSliceIter (Std.U64 × Std.U32))) (core.iter.traits.collect.IntoIterator.Blanket Bits)
        Slots.sections.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared1PairU64U32MapSuccessorsU64closureclosure_2) (IteratorSliceIter Placement))
      Placements.kept.closure.Insts.CoreOpsFunctionFnMutTupleShared2PairUsizeShared1PlacementBool).Yields it pairs ∧
    pairs.map (fun x => (x.1.val,x.2)) = ((sections p.slots.blocks.val).zip p.stored.val).filter fun x => x.2.disposition = .Retained := by
  obtain ⟨blocks,all,same⟩ := numbered p.slots.blocks.deref
  have small : ∀ x ∈ blocks, 64*x.1.val+63 ≤ Std.Usize.max := by
    intro x mem
    have : (x.2,x.1.val) ∈ p.slots.blocks.val.zipIdx := by
      have := List.mem_map_of_mem (f := fun x : Std.Usize × Std.U64 × Std.U32 => (x.2,x.1.val)) mem
      rw [same] at this; simpa [alloc.vec.Vec.deref] using this
    have := (List.mem_zipIdx this).2.1
    have : Std.Usize.max % 64 = 63 := by simp only [Std.Usize.max,Std.Usize.numBits]; rcases System.Platform.numBits_eq with e | e <;> simp [e]
    omega
  have flat := flattened (into := core.iter.traits.collect.IntoIterator.Blanket Bits) (f := ())
    (fn := Slots.sections.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared1PairU64U32MapSuccessorsU64closureclosure_2)
    (g := fun x => (ones x.2.1.val).map (number x.1)) all fun x mem => by
      refine ⟨⟨(ahead x.2.1,()),x.1⟩,⟨(ahead x.2.1,()),x.1⟩,?_,rfl,block x.1 (small x mem) _ _ rfl⟩
      obtain ⟨n,own,before⟩ := x
      show Slots.sections.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared1PairU64U32MapSuccessorsU64closureclosure_2.call_mut () (n,own,before) = _
      unfold Slots.sections.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared1PairU64U32MapSuccessorsU64closureclosure_2.call_mut
      exact step (filtered _ _ _ rfl) (step rfl (step rfl rfl))
  have both := zipped flat (Iterator.Yields.ofSlice p.stored.deref 0)
  have picked := both.filter Placements.kept.closure.Insts.CoreOpsFunctionFnMutTupleShared2PairUsizeShared1PlacementBool () (fun x => decide (x.2.disposition = .Retained)) fun x _ => by
    obtain ⟨n,q⟩ := x
    show Placements.kept.closure.Insts.CoreOpsFunctionFnMutTupleShared2PairUsizeShared1PlacementBool.call_mut () (n,q) = _
    unfold Placements.kept.closure.Insts.CoreOpsFunctionFnMutTupleShared2PairUsizeShared1PlacementBool.call_mut Placement.dropped
    cases h : q.disposition <;>
      simp [h,core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,bald_pe_write_plan.Disposition.Insts.CoreCmpPartialEqDisposition.eq] <;> decide
  refine ⟨_,_,?_,picked,?_⟩
  · unfold Placements.kept Slots.impl.sections
    exact step (step rfl (step rfl rfl)) (step (step rfl rfl) rfl)
  · have numbers : ((blocks.flatMap fun x => (ones x.2.1.val).map (number x.1)).map (·.val)) = sections p.slots.blocks.val := by
      unfold sections
      rw [show p.slots.blocks.val.zipIdx = blocks.map (fun x => (x.2,x.1.val)) by rw [same]; simp [alloc.vec.Vec.deref],List.map_flatMap,List.flatMap_map]
      refine List.flatMap_congr fun x mem => ?_
      rw [List.map_map]
      refine List.map_congr_left fun z hz => ?_
      have : z < 64 := List.mem_range.mp (List.mem_filter.mp hz).1
      exact number_is (by have := small x mem; omega)
    rw [← numbers,List.drop_zero,List.zip_map_left,List.filter_map,show p.stored.deref.val = p.stored.val by simp [alloc.vec.Vec.deref]]
    rfl

#print axioms kept_gives
#print axioms mem_sections
#print axioms sections_ascend
end KeptSections
