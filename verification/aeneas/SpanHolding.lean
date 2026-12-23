import SpanLast

/-! An index of ranges finds whether any one of them holds the whole of another range. -/
open Aeneas Aeneas.Std Result bald_elf_replace_spans
open core.iter.traits.iterator
namespace SpanHolding

set_option linter.unusedSimpArgs false

abbrev Range := Std.U64 × Std.U64

/-- The end of a range in unbounded arithmetic. -/
def stop (r : Range) : Nat := r.1.val + r.2.val

/-- The owner starts no later and ends no earlier. -/
def Owns (o q : Range) : Prop := o.1.val ≤ q.1.val ∧ stop q ≤ stop o

instance (o q : Range) : Decidable (Owns o q) := inferInstanceAs (Decidable (_ ∧ _))

/-- The test is exact for every owner which starts at or before the range asked about. -/
theorem holds_exact (o q : Range) (before : o.1.val ≤ q.1.val) :
    holds_from o q.1 q.2 = ok (decide (Owns o q)) := by
  obtain ⟨at_,len⟩ := o
  obtain ⟨start,size⟩ := q
  obtain ⟨d,checked,wrapping,dv⟩ := Straight.minus64 start at_ before
  simp only [holds_from, uncurry, lift, checked, wrapping, bind_ok, bind_tc_ok]
  have diff : (core.num.U64.overflowing_sub len size).1.val = (len.val + (2^64 - size.val)) % 2^64 := by
    change (BitVec.sub len.bv size.bv).toNat = _
    simp [BitVec.toNat_sub, Nat.add_comm]
  have over : (core.num.U64.overflowing_sub len size).2 = decide (len.val < size.val) := by
    simp [core.num.U64.overflowing_sub, UScalar.overflowing_sub, BitVec.usubOverflow]
  have ls : len.val < 2^64 := len.bv.isLt
  have ss : size.val < 2^64 := size.bv.isLt
  change at_.val ≤ start.val at before
  change d.val = start.val - at_.val at dv
  congr 1
  rw [over]
  by_cases big : len.val < size.val
  · have not : ¬ Owns (at_,len) (start,size) := by simp only [Owns, stop]; omega
    simp [big, not]
  · rw [Nat.add_comm, ← Nat.sub_add_comm ss.le] at diff
    have diff : (core.num.U64.overflowing_sub len size).1.val = len.val - size.val := by
      rw [diff, show 2^64 + len.val - size.val = (len.val - size.val) + 2^64 by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    generalize (core.num.U64.overflowing_sub len size).1 = m at diff ⊢
    have same : d ≤ m ↔ Owns (at_,len) (start,size) := by
      simp only [UScalar.le_equiv, Owns, stop]; omega
    simp [big, same]

/-- The owners which survive, given the last one kept: a range inside it cannot add an answer. -/
def kept : Range → List Range → List Range
  | o, [] => [o]
  | o, r :: rs => if Owns o r then kept o rs else o :: kept r rs

abbrev inside := holding_index.closure_1.Insts.CoreOpsFunctionFnMutPairMut0PairU64U64Mut1PairU64U64Bool

private theorem scanned (o : Range) (rs : List Range)
    (order : (o :: rs).Pairwise fun a b => a.1.val ≤ b.1.val) :
    alloc.vec.Vec.dedup_by.scan inside () o rs = ok (kept o rs) := by
  induction rs generalizing o with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp order
    have call : inside.call_mut () (r,o) = ok ((decide (Owns o r),r,o),()) := by
      obtain ⟨a,b⟩ := r
      simp only [inside, core.ops.function.FnMut.updatesFirst,
        holding_index.closure_1.Insts.CoreOpsFunctionFnMutPairMut0PairU64U64Mut1PairU64U64Bool.call_mut,
        uncurry, show holds_from o a b = _ from holds_exact o (a,b) (first _ (by simp)), bind_ok, bind_tc_ok]
    rw [alloc.vec.Vec.dedup_by.scan, kept, call]
    simp only [uncurry, bind_ok, bind_tc_ok, decide_eq_true_eq]
    split
    · exact ih o (List.pairwise_cons.mpr ⟨fun y m => first y (List.mem_cons_of_mem _ m),
        (List.pairwise_cons.mp rest).2⟩)
    · simp only [ih r rest, bind_tc_ok]

/-- Dropping an owner inside another changes no answer. -/
theorem kept_exact (o : Range) (rs : List Range) (q : Range) :
    (∃ x ∈ kept o rs, Owns x q) ↔ ∃ x ∈ o :: rs, Owns x q := by
  induction rs generalizing o with
  | nil => rfl
  | cons r rs ih =>
    rw [kept]
    split
    · rename_i held
      rw [ih o]
      simp only [List.mem_cons, exists_eq_or_imp]
      have : Owns r q → Owns o q := fun h => ⟨held.1.trans h.1,h.2.trans held.2⟩
      tauto
    · simp only [List.mem_cons, exists_eq_or_imp] at ih ⊢
      rw [ih r]

/-- Starts are in order, and each end is above those before it. -/
def Ladder (a b : Range) : Prop := a.1.val ≤ b.1.val ∧ stop a < stop b

theorem kept_ladder (o : Range) (rs : List Range) (order : (o :: rs).Pairwise fun a b => a.1.val ≤ b.1.val) :
    (kept o rs).Pairwise Ladder ∧ ∀ x ∈ kept o rs, x = o ∨ Ladder o x := by
  induction rs generalizing o with
  | nil => simp [kept]
  | cons r rs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp order
    rw [kept]
    split
    · exact ih o (List.pairwise_cons.mpr ⟨fun y m => first y (List.mem_cons_of_mem _ m),
        (List.pairwise_cons.mp rest).2⟩)
    · rename_i free
      have next : Ladder o r := by
        have := first r (by simp)
        simp only [Owns, not_and] at free
        exact ⟨this,by have := free this; omega⟩
      obtain ⟨ladder,above⟩ := ih r rest
      have all : ∀ x ∈ kept r rs, Ladder o x := by
        intro x m
        rcases above x m with rfl | h
        · exact next
        · exact ⟨next.1.trans h.1,next.2.trans h.2⟩
      refine ⟨List.pairwise_cons.mpr ⟨all,ladder⟩,fun x m => ?_⟩
      rcases List.mem_cons.mp m with rfl | later
      · exact .inl rfl
      · exact .inr (all x later)

private theorem sorts : core.slice.Slice.KeyOrder
    holding_index.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairU64U64U64
    core.cmp.OrdU64 () (fun a b : Range => decide (a.1.val < b.1.val)) := by
  refine ⟨⟨fun r => r.1,fun _ => rfl,fun a b => ?_⟩,?_,?_⟩
  · simp [core.cmp.impls.PartialOrdU64.lt]
  · intro a b h; simp at *; omega
  · intro a b c h g; simp at *; omega

/-- The index keeps a ladder of owners which gives the same answers as all the ranges. -/
theorem indexed (v : alloc.vec.Vec Range) :
    ∃ out : alloc.vec.Vec Range, holding_index v = ok out ∧ out.val.Pairwise Ladder ∧
      ∀ q, (∃ x ∈ out.val, Owns x q) ↔ ∃ x ∈ v.val, Owns x q := by
  obtain ⟨s,sorted,perm,order⟩ := Straight.result (core.slice.Slice.sort_unstable_by_key.spec _ _ v.slice () _ sorts)
  have order : s.val.Pairwise fun a b => a.1.val ≤ b.1.val := order.imp fun h => by simpa using h
  let u : alloc.vec.Vec Range := ⟨s⟩
  have uv : u.val = s.val := rfl
  have start (out : alloc.vec.Vec Range) (run : alloc.vec.Vec.dedup_by inside u () = ok out) :
      holding_index v = ok out := by
    simp only [u, inside] at run
    simp only [holding_index, alloc.vec.Vec.deref_mut, lift, uncurry, bind_ok, bind_tc_ok, sorted, run]
  match h : s.val with
  | [] =>
    have none : v.val = [] := by rw [h] at perm; exact perm.nil_eq.symm
    refine ⟨u,start u ?_,by simp [uv, h],fun q => by simp [uv, h, none]⟩
    unfold alloc.vec.Vec.dedup_by
    split
    · rfl
    · rename_i eq; simp [uv, h] at eq
  | o :: rs =>
    obtain ⟨out,run,is⟩ := Straight.result
      (alloc.vec.Vec.dedup_by_eq inside u () o rs _ (uv.trans h) (scanned o rs (h ▸ order)))
    refine ⟨out,start out run,is ▸ (kept_ladder o rs (h ▸ order)).1,fun q => ?_⟩
    rw [is, kept_exact o rs q, ← h]
    exact exists_congr fun x => and_congr_left fun _ => perm.mem_iff

abbrev starts := holding_index.closure_2.closure.Insts.CoreOpsFunctionFnTupleShared1PairU64U64Bool

/-- In a ladder the last owner which starts early enough decides. -/
theorem asked (v : alloc.vec.Vec Range) (ladder : v.val.Pairwise Ladder) (q : Range) :
    holding_index.closure_2.Insts.CoreOpsFunctionFnPairU64U64Bool.call v q =
      ok (decide (∃ x ∈ v.val, Owns x q)) := by
  obtain ⟨start,size⟩ := q
  have dv : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
  have order : SpanLast.Prefix (fun x : Range => decide (x.1 ≤ start)) (alloc.vec.Vec.deref v).val := by
    rw [dv]
    refine ladder.imp fun {a b} h => ?_
    simp only [decide_eq_true_eq, UScalar.le_equiv]
    exact h.1.trans
  have run := SpanLast.found (inst := starts) (f := start) (fun x => rfl) (alloc.vec.Vec.deref v) order
  rw [dv] at run
  simp only [holding_index.closure_2.Insts.CoreOpsFunctionFnPairU64U64Bool.call, uncurry, run, bind_ok, bind_tc_ok]
  cases h : (v.val.filter fun x : Range => decide (x.1 ≤ start)).getLast? with
  | none =>
    rw [List.getLast?_eq_none_iff, List.filter_eq_nil_iff] at h
    simp only [core.option.Option.is_some_and]
    congr 1; symm
    simp only [decide_eq_false_iff_not, not_exists, not_and]
    intro x m w
    exact h x m (by simpa using w.1)
  | some x =>
    obtain ⟨before,split⟩ := List.getLast?_eq_some_iff.mp h
    have mem : x ∈ v.val.filter fun x : Range => decide (x.1 ≤ start) := by rw [split]; simp
    obtain ⟨mem,low⟩ := List.mem_filter.mp mem
    simp at low
    have test : holding_index.closure_2.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0PairU64U64Bool.call_once
        (start,size) x = ok (decide (Owns x (start,size))) := holds_exact x (start,size) low
    simp only [core.option.Option.is_some_and, test]
    congr 1
    rw [decide_eq_decide]
    refine ⟨fun w => ⟨x,mem,w⟩,?_⟩
    rintro ⟨y,m,w⟩
    have there : y ∈ before ++ [x] := by rw [← split]; exact List.mem_filter.mpr ⟨m,by simpa using w.1⟩
    rcases List.mem_append.mp there with early | last
    · have g : (before ++ [x]).Pairwise Ladder := by rw [← split]; exact ladder.filter _
      exact ⟨low,w.2.trans ((List.pairwise_append.mp g).2.2 y early x (by simp)).2.le⟩
    · obtain rfl : y = x := by simpa using last
      exact w

/-- For any ranges, in any order, the answer is whether one of them owns the range asked about. -/
theorem holding_exact {I : Type} (source : Iterator I Range) (i : I) (rs : List Range) (yields : source.Yields i rs)
    (bound : rs.length ≤ Usize.max) :
    ∃ v, holding source i = ok v ∧ ∀ q,
      holding_index.closure_2.Insts.CoreOpsFunctionFnPairU64U64Bool.call v q = ok (decide (∃ x ∈ rs, Owns x q)) := by
  obtain ⟨w,all,same⟩ := yields.collect bound
  obtain ⟨v,run,ladder,exact⟩ := indexed w
  refine ⟨v,by simp only [holding, all, run, bind_ok, bind_tc_ok],fun q => ?_⟩
  rw [asked v ladder q]
  congr 1
  rw [decide_eq_decide, exact q, same]

#print axioms holds_exact
#print axioms kept_exact
#print axioms asked
#print axioms holding_exact
end SpanHolding
