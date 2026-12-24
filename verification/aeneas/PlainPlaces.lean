import ElfReplaceOwn
import IteratorStream
import PartialLoop
import ParseRun

/-! The old places that sections without a name can take again. Each is one of the object's old ranges, and no address of a pinned
name is in it or at its end. -/
open Aeneas Aeneas.Std Result ControlFlow bald_elf_replace_own
namespace PlainPlaces

variable {σ : Type} [Foreign σ] [Calls σ]
abbrev Own (σ : Type) [Foreign σ] := bald_elf_replace_spans.Own (σ := σ)
abbrev Range := Std.U64 × Std.U64 × Bool

/-- The places given to `own`, one after the other. -/
inductive Given : Own σ → List (Std.Usize × Std.U64 × Std.U64) → Own σ → Prop
  | none (o) : Given o [] o
  | more {o o' o'' : Own σ} {gs k a n} (so : Given o gs o') (one : bald_elf_replace_spans.Own.give o' k a n = ok o'') :
      Given o (gs ++ [(k,a,n)]) o''

/-- A range that nothing outside of the object knows. -/
def Plain (ranges : List Range) (pins : List Std.U64) (a n : Std.U64) : Prop :=
  (∃ e, (a,n,e) ∈ ranges) ∧ n ≠ 0#u64 ∧ ∀ p ∈ pins, ¬(a.val ≤ p.val ∧ p.val ≤ a.val + n.val)

variable {T : Type} (inst : core.iter.traits.iterator.Iterator T Std.U64)

theorem saturated (x y : Std.U64) : (core.num.U64.saturating_add x y).val = min (2^64 - 1) (x.val + y.val) := by
  unfold core.num.U64.saturating_add UScalar.saturating_add
  rw [UScalar.max_def]
  change (BitVec.ofNat 64 (min (2^64 - 1) (x.val + y.val))).toNat = _
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

/-- The first pinned address from `a` on tells whether any is in the range or at its end. -/
theorem looked (l : Slice Std.U64) (sorted : l.val.Pairwise fun a b => a.val ≤ b.val) (a n : Std.U64) :
    ∃ i, core.slice.Slice.partition_point (places.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4U64Bool inst) l a = ok i ∧
      ∀ o, core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U64) l i = ok o →
        core.option.Option.is_some_and (places.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared3U64Bool inst) o (a,n) = ok false →
        ∀ p ∈ l.val, ¬(a.val ≤ p.val ∧ p.val ≤ a.val + n.val) := by
  let cut := l.val.findIdx fun p => decide (a.val ≤ p.val)
  have within : cut ≤ l.val.length := List.findIdx_le_length
  have splits : ∀ i (hi : i < l.val.length), l.val[i].val < a.val ↔ i < cut := by
    intro i hi
    constructor
    · intro lt
      by_contra no
      have at_ : cut < l.val.length := by omega
      have here : a.val ≤ l.val[cut].val := by simpa using List.findIdx_getElem (w := at_)
      rcases Nat.lt_or_ge cut i with h | h
      · have := List.pairwise_iff_getElem.mp sorted cut i at_ hi h; omega
      · obtain rfl : i = cut := by omega
        omega
    · intro lt
      have := List.not_of_lt_findIdx lt
      simpa using this
  obtain ⟨i,run,val⟩ := Straight.result (core.slice.Slice.partition_point.spec
    (places.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4U64Bool inst) l a cut within (by
      intro j hj
      show ok (decide (l.val[j].val < a.val),a) = _
      rw [decide_eq_decide.mpr (splits j hj)]))
  refine ⟨i,run,fun o got ask p hp => ?_⟩
  have is : o = l.val[cut]? := by rw [← val]; simpa [core.slice.Slice.get] using got.symm
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hp
  rintro ⟨low,high⟩
  have past : cut ≤ j := by have := (splits j hj).not; omega
  have at_ : cut < l.val.length := by omega
  rw [is,List.getElem?_eq_getElem at_] at ask
  have small : l.val[cut].val ≤ l.val[j].val := by
    rcases Nat.lt_or_eq_of_le past with h | h
    · exact List.pairwise_iff_getElem.mp sorted cut j at_ hj h
    · simp [h]
  have far : ¬ l.val[cut].val ≤ (core.num.U64.saturating_add a n).val := by
    obtain ⟨i2,h,t⟩ := PartialLoop.bound (m := lift (core.num.U64.saturating_add a n)) (f := fun i => ok (decide (l.val[cut] ≤ i))) ask
    obtain rfl : core.num.U64.saturating_add a n = i2 := ParseRun.same h
    exact of_decide_eq_false (ParseRun.same t)
  rw [saturated] at far
  have : l.val[cut].val < 2^64 := l.val[cut].bv.isLt
  omega

/-- **The places are plain.** -/
theorem places_known (image : bald_elf_replace_elf.Elf) (ranges : Slice Range) (pinned : T) (pins : List Std.U64)
    (yields : inst.Yields pinned pins) (bound : pins.length ≤ Std.Usize.max) (own : Own σ)
    (ran : places inst image ranges pinned = ok own) :
    ∃ start gs, bald_elf_replace_spans.Own.Insts.CoreDefaultDefault.default = ok start ∧ Given start gs own ∧
      ∀ g ∈ gs, Plain ranges.val pins g.2.1 g.2.2 := by
  unfold places at ran
  obtain ⟨v,collected,same⟩ := yields.collect bound
  obtain ⟨v',h,ran⟩ := PartialLoop.bound ran
  obtain rfl : v' = v := ParseRun.same (h.symm.trans collected)
  obtain ⟨⟨s,back⟩,h,ran⟩ := PartialLoop.bound ran
  obtain ⟨s1,sort,perm,sorted⟩ := Straight.result (core.slice.Slice.sort_unstable_u64.spec s)
  obtain ⟨s1',h1,ran⟩ := PartialLoop.bound ran
  obtain rfl : s1' = s1 := ParseRun.same (h1.symm.trans sort)
  have view : s.val = v'.val ∧ ∀ x, (back x).val = x.val := by
    have := ParseRun.same h
    simp only [alloc.vec.Vec.deref_mut,Prod.mk.injEq] at this
    obtain ⟨rfl,rfl⟩ := this
    exact ⟨rfl,fun _ => rfl⟩
  obtain ⟨start,begins,ran⟩ := PartialLoop.bound ran
  obtain ⟨i,h,ran⟩ := PartialLoop.bound ran
  obtain rfl : (⟨ranges,0⟩ : core.slice.iter.Iter _) = i := ParseRun.same h
  obtain ⟨it,h,ran⟩ := PartialLoop.bound ran
  obtain rfl : (⟨⟨ranges,0⟩,()⟩ : core.iter.adapters.filter.Filter _ _) = it := ParseRun.same h
  refine ⟨start,?_⟩
  have pins_ : ∀ p, p ∈ s1'.val ↔ p ∈ pins := fun p => by rw [perm.mem_iff,view.1,same]
  suffices ∃ gs, Given start gs own ∧ ∀ g ∈ gs, Plain ranges.val pins g.2.1 g.2.2 from
    let ⟨gs,a,b⟩ := this; ⟨gs,begins,a,b⟩
  let keep : Range → Bool := fun t => t.2.1 != 0#u64
  let next := (core.iter.traits.iterator.IteratorFilter (core.iter.traits.iterator.IteratorSliceIter Range)
    (places.closure.Insts.CoreOpsFunctionFnMutTupleShared4Shared3TupleU64U64BoolBool inst)).next
  refine PartialLoop.returns
    (fun (x : core.iter.adapters.filter.Filter (core.slice.iter.Iter Range) (places.closure T) × Own σ) =>
      (∃ xs, IteratorStream.Reads next x.1 xs ∧ ∀ t ∈ xs, t ∈ ranges.val ∧ keep t = true) ∧
      ∃ gs, Given start gs x.2 ∧ ∀ g ∈ gs, Plain ranges.val pins g.2.1 g.2.2)
    (fun o => ∃ gs, Given start gs o ∧ ∀ g ∈ gs, Plain ranges.val pins g.2.1 g.2.2) ?_
    ⟨⟨ranges.val.filter keep,IteratorStream.filter _ _ () keep (fun _ => rfl) (IteratorStream.slice ranges),
      fun t ht => List.mem_filter.mp ht⟩,[],.none _,by simp⟩ ran
  rintro ⟨it,o⟩ r ⟨⟨xs,reads,from_⟩,gs,given,plain⟩ ran
  simp only [places_loop.body] at ran
  obtain ⟨⟨o1,it1⟩,step,ran⟩ := PartialLoop.bound ran
  cases reads with
  | nil stop =>
    obtain ⟨rfl,rfl⟩ : none = o1 ∧ _ = it1 := by have := ParseRun.same (stop.symm.trans step); simpa using this
    obtain rfl := ParseRun.same ran
    exact ⟨gs,given,plain⟩
  | @cons _ j x xs got rest =>
    obtain ⟨rfl,rfl⟩ : some x = o1 ∧ j = it1 := by have := ParseRun.same (got.symm.trans step); simpa using this
    obtain ⟨a,n,e⟩ := x
    have more : ∃ xs, IteratorStream.Reads next j xs ∧ ∀ t ∈ xs, t ∈ ranges.val ∧ keep t = true :=
      ⟨xs,rest,fun t ht => from_ t (List.mem_cons_of_mem _ ht)⟩
    obtain ⟨mem,size⟩ := from_ (a,n,e) (List.mem_cons_self ..)
    obtain ⟨cut,found,sound⟩ := looked inst (back s1').deref (by simp only [alloc.vec.Vec.deref,Slice.from_val]; rw [view.2]; exact sorted) a n
    obtain ⟨cut',h,ran⟩ := PartialLoop.bound ran
    obtain rfl : cut' = cut := ParseRun.same (h.symm.trans found)
    obtain ⟨o2,h2,ran⟩ := PartialLoop.bound ran
    obtain ⟨b,h3,ran⟩ := PartialLoop.bound ran
    cases b with
    | true =>
      obtain rfl := ParseRun.same ran
      exact ⟨more,gs,given,plain⟩
    | false =>
      simp only [Bool.false_eq_true,ite_false] at ran
      obtain ⟨o3,_,ran⟩ := PartialLoop.bound ran
      cases o3 with
      | none =>
        obtain rfl := ParseRun.same ran
        exact ⟨more,gs,given,plain⟩
      | some k =>
        simp only at ran
        obtain ⟨own1,put,ran⟩ := PartialLoop.bound ran
        obtain rfl := ParseRun.same ran
        refine ⟨more,_,.more given put,fun g hg => ?_⟩
        rcases List.mem_append.mp hg with hg | hg
        · exact plain g hg
        · obtain rfl := List.mem_singleton.mp hg
          refine ⟨⟨e,mem⟩,by simpa [keep] using size,fun p hp => sound o2 h2 h3 p ?_⟩
          simp only [alloc.vec.Vec.deref,Slice.from_val]
          rw [view.2]; exact (pins_ p).mpr hp

#print axioms places_known

end PlainPlaces
