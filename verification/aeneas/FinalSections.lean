import FastRelocs

/-! The count in SECTION fields when some debug sections are written a second time. The first pass counts the sections without
`.reloc`. The second pass runs once the count is final, so its fields must not grow again. -/
open Aeneas Aeneas.Std Result bald_pe_fast_reloc
open PeBytes (raw)
open PeStore (part)
open PeLink.Tables (leBytes)
open FastStore
namespace FinalSections
set_option linter.unusedSimpArgs false

abbrev Span := core.ops.range.Range Std.Usize

def Within (l : List Span) (k : Nat) : Prop := ∃ r ∈ l, r.start.val ≤ k ∧ k < r.end.val

/-- No range is inverted and no two overlap. -/
def Disjoint (l : List Span) : Prop :=
  (∀ r ∈ l, r.start.val ≤ r.end.val) ∧ l.Pairwise fun r s => r.end.val ≤ s.start.val ∨ s.end.val ≤ r.start.val

private def below (r s : Span) : Bool :=
  decide (r.start.val < s.start.val ∨ r.start.val = s.start.val ∧ r.end.val < s.end.val)

private theorem sorts : core.slice.Slice.KeyOrder
    discard_rewritten.closure.Insts.CoreOpsFunctionFnMutTupleShared2RangeUsizePairUsizeUsize
    (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize) () below := by
  refine ⟨⟨fun r => (r.start,r.end),fun _ => rfl,fun r s => ?_⟩,?_,?_⟩
  · have part (x y : Std.Usize) : core.cmp.impls.PartialOrdUsize.partial_cmp x y = some (compare x.val y.val) := rfl
    obtain ⟨a,s'⟩ := r
    obtain ⟨b,t⟩ := s
    show core.cmp.PartialOrd.lt_body (core.tuple.PartialOrdPair.partial_cmp core.cmp.OrdUsize.partialOrdInst
      core.cmp.OrdUsize.partialOrdInst) (a,s') (b,t) = _
    simp only [core.cmp.PartialOrd.lt_body,core.tuple.PartialOrdPair.partial_cmp,below,liftFun2,lift,part,bind_ok,bind_tc_ok]
    rcases Nat.lt_trichotomy a.val b.val with h | h | h
    · simp [Nat.compare_eq_lt.mpr h,h]
    · rcases Nat.lt_trichotomy s'.val t.val with k | k | k
      · simp [Nat.compare_eq_eq.mpr h,Nat.compare_eq_lt.mpr k,h,k]
      · simp [Nat.compare_eq_eq.mpr h,Nat.compare_eq_eq.mpr k,h,k]
      · simp [Nat.compare_eq_eq.mpr h,Nat.compare_eq_gt.mpr k,h,show ¬ s'.val < t.val by omega]
    · simp [Nat.compare_eq_gt.mpr h,show ¬ a.val < b.val by omega,show ¬ a.val = b.val by omega]
  · intro r s h; simp only [below,decide_eq_true_eq,decide_eq_false_iff_not] at *; omega
  · intro r s t h g; simp only [below,decide_eq_false_iff_not] at *; omega

/-- The ranges that start at or before `k` come first. -/
private theorem cut_at (l : List Span) (order : l.Pairwise fun r s => r.start.val ≤ s.start.val) (k : Nat) :
    ∃ cut ≤ l.length, ∀ i (hi : i < l.length), l[i].start.val ≤ k ↔ i < cut := by
  induction l with
  | nil => exact ⟨0,Nat.le_refl _,fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | cons r l ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp order
    by_cases h : r.start.val ≤ k
    · obtain ⟨cut,le,is⟩ := ih rest
      refine ⟨cut+1,by simpa using le,fun i hi => ?_⟩
      cases i with
      | zero => simp [h]
      | succ i => simpa using is i (by simpa using hi)
    · refine ⟨0,Nat.zero_le _,fun i hi => ?_⟩
      cases i with
      | zero => simp [h]
      | succ i =>
        have := first _ (List.getElem_mem (by simpa using hi : i < l.length))
        simp only [List.getElem_cons_succ]; omega

/-- For disjoint ranges in any order, the sites outside all of them stay, in order. -/
theorem discard_exact (sites : alloc.vec.Vec Std.Usize) (rewritten : Slice Span) (apart : Disjoint rewritten.val) :
    ∃ kept out, discard_rewritten sites rewritten = ok (kept,out) ∧
      ∃ keep : Std.Usize → Bool, kept.val = sites.val.filter keep ∧ ∀ k, keep k = true ↔ ¬ Within rewritten.val k.val := by
  classical
  unfold discard_rewritten
  by_cases none_ : sites.val = []
  · refine ⟨sites,rewritten,?_,fun k => decide (¬ Within rewritten.val k.val),by simp [none_],by simp⟩
    simp [alloc.vec.Vec.is_empty,none_]
  obtain ⟨s,sorted,perm,order⟩ := Straight.result (core.slice.Slice.sort_unstable_by_key.spec _ _ rewritten () _ sorts)
  have some_ : alloc.vec.Vec.is_empty sites = ok false := by simp [alloc.vec.Vec.is_empty,none_]
  have starts : s.val.Pairwise fun r s => r.start.val ≤ s.start.val := order.imp fun {a b} h => by
    simp only [below,decide_eq_false_iff_not] at h; omega
  have sound : Disjoint s.val := by
    refine ⟨fun r m => apart.1 r (perm.mem_iff.mp m),?_⟩
    exact (perm.pairwise_iff (fun {a b} h => h.symm)).mpr apart.2
  have same (k : Nat) : Within s.val k ↔ Within rewritten.val k := by
    simp only [Within,perm.mem_iff]
  have test (k : Std.Usize) : discard_rewritten.closure_1.Insts.CoreOpsFunctionFnMutTupleShared3UsizeBool.call_mut s k =
      ok (decide (¬ Within rewritten.val k.val),s) := by
    obtain ⟨cut,le,is⟩ := cut_at s.val starts k.val
    obtain ⟨next,search,nv⟩ := Straight.result (core.slice.Slice.partition_point.spec
      discard_rewritten.closure_1.closure.Insts.CoreOpsFunctionFnMutTupleShared5RangeUsizeBool s k cut le (fun i hi => by
        simp only [discard_rewritten.closure_1.closure.Insts.CoreOpsFunctionFnMutTupleShared5RangeUsizeBool.call_mut]
        have : (s.val[i].start ≤ k) = (i < cut) := propext (is i hi)
        simp only [this]))
    simp only [discard_rewritten.closure_1.Insts.CoreOpsFunctionFnMutTupleShared3UsizeBool.call_mut,search,bind_ok,bind_tc_ok]
    rw [← same]
    by_cases zero : next = 0#usize
    · have : cut = 0 := by rw [← nv,zero]; rfl
      have out : ¬ Within s.val k.val := by
        rintro ⟨r,m,a,_⟩
        obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem m
        have := (is i hi).mp a; omega
      rw [ite_eq_left zero]; simp [out]
    · have pos : next.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
      obtain ⟨last,sub,sub',lv⟩ := Straight.minusSize next 1#usize (by change 1 ≤ next.val; omega)
      have lv : last.val = next.val-1 := lv
      have inside : last.val < s.val.length := by omega
      have get : Slice.index_usize s last = ok s.val[last.val] := by simp [Slice.index_usize,inside]
      have holds : s.val[last.val].end.val ≤ k.val ↔ ¬ Within s.val k.val := by
        have before := (is last.val inside).mpr (by omega)
        constructor
        · rintro done ⟨r,m,a,b⟩
          obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem m
          have := (is i hi).mp a
          have ne : i ≠ last.val := by rintro rfl; omega
          have lt : i < last.val := by omega
          have p := List.pairwise_iff_getElem.mp sound.2 i last.val hi inside lt
          have q := List.pairwise_iff_getElem.mp order i last.val hi inside lt
          simp only [below,decide_eq_false_iff_not] at q
          have := sound.1 _ (List.getElem_mem inside)
          omega
        · intro out
          by_contra h
          exact out ⟨_,List.getElem_mem inside,before,by omega⟩
      rw [ite_eq_right zero]
      simp only [lift,sub,sub',get,bind_ok,bind_tc_ok]
      have : (s.val[last.val].end ≤ k) = (¬ Within s.val k.val) := propext holds
      simp only [this]
  obtain ⟨kept,filtered,kv⟩ : ∃ kept, alloc.vec.Vec.retain
      discard_rewritten.closure_1.Insts.CoreOpsFunctionFnMutTupleShared3UsizeBool sites s = ok kept ∧
      kept.val = sites.val.filter fun k => decide (¬ Within rewritten.val k.val) :=
    ⟨_,alloc.vec.Vec.retain_filter _ sites s _ test,by simp⟩
  refine ⟨kept,s,?_,_,kv,by simp⟩
  simp only [some_,sorted,filtered,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]

/-- Every field ends with the final number, once, and no other byte changes. -/
theorem final_fields (file : Slice Std.U8) (sites : alloc.vec.Vec Std.Usize) (rewritten : Slice Span) (number : Nat)
    (apart : Disjoint rewritten.val) (room : ∀ k ∈ sites.val, k.val+2 ≤ file.val.length)
    (clear : sites.val.Pairwise fun j k => j.val+2 ≤ k.val ∨ k.val+2 ≤ j.val)
    (first : ∀ k ∈ sites.val, ¬ Within rewritten.val k.val → word file.val k.val 2 = number)
    (second : ∀ k ∈ sites.val, Within rewritten.val k.val → word file.val k.val 2 = (number+1)%2^16) :
    ∃ kept spans out, discard_rewritten sites rewritten = ok (kept,spans) ∧
      finish_absolute_sections file kept.slice true = ok out ∧ out.val.length = file.val.length ∧
      (∀ k ∈ sites.val, part (raw out.val) k.val 2 = leBytes 2 ((number+1)%2^16)) ∧
      ∀ j n, (∀ k ∈ sites.val, k.val+2 ≤ j ∨ j+n ≤ k.val) → part (raw out.val) j n = part (raw file.val) j n := by
  obtain ⟨kept,spans,run,keep,are,exactly⟩ := discard_exact sites rewritten apart
  have mem (k : Std.Usize) : k ∈ kept.slice.val ↔ k ∈ sites.val ∧ ¬ Within rewritten.val k.val := by
    change k ∈ kept.val ↔ _
    rw [are,List.mem_filter,exactly]
  have sub : kept.val.Sublist sites.val := by rw [are]; exact List.filter_sublist
  obtain ⟨out,go,len,did,rest⟩ := FastRelocs.finish_counts file kept.slice (fun k m => room k ((mem k).mp m).1) (clear.sublist sub)
  refine ⟨kept,spans,out,run,go,len,fun k m => ?_,fun j n h => rest j n fun k m => h k ((mem k).mp m).1⟩
  by_cases h : Within rewritten.val k.val
  · have still : part (raw out.val) k.val 2 = part (raw file.val) k.val 2 := by
      refine rest _ _ fun j hj => ?_
      obtain ⟨mj,out_⟩ := (mem j).mp hj
      have ne : j ≠ k := by rintro rfl; exact out_ h
      let away (j k : Std.Usize) : Prop := j.val+2 ≤ k.val ∨ k.val+2 ≤ j.val
      have : Std.Symm away := ⟨fun a b h => h.symm⟩
      exact List.Pairwise.forall (R := away) clear mj m ne
    have spell : part (raw file.val) k.val 2 = raw (part file.val k.val 2) := by
      simp [raw,part,List.map_take,List.map_drop]
    have two : (part file.val k.val 2).length = 2 := by have := room k m; simp [part]; omega
    rw [still,spell,PeBytes.raw_spells,two]
    exact congrArg _ (second k m h)
  · rw [did k ((mem k).mpr ⟨m,h⟩),first k m h]

#print axioms discard_exact
#print axioms final_fields
end FinalSections
