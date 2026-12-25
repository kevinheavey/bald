import RepairRows
import OutputPatchValidate

/-! The ranges that a patch claims share no byte, for any number of ranges in any order. -/
open Aeneas Aeneas.Std Result bald_output_patch_validate
open core.iter.traits.iterator
namespace PlanApart
set_option linter.unusedSimpArgs false

abbrev Place := core.ops.range.Range Std.Usize

/-- One of the two ends before the other starts. -/
def Off (a b : Place) : Prop := a.end.val ≤ b.start.val ∨ b.end.val ≤ a.start.val

/-- Some range starts before the one in front of it ends. -/
def clash : List Place → Bool
  | a :: b :: rest => decide (b.start.val < a.end.val) || clash (b :: rest)
  | _ => false

def pairs : List Place → List (List Place)
  | a :: b :: rest => [a,b] :: pairs (b :: rest)
  | _ => []

private theorem windows_yield (l : List Place) (s : Slice Place) (is : s.val = l) (pos : 0 < (2#usize).val) :
    ∃ ws, (IteratorWindows Place).Yields ⟨s,2#usize,pos⟩ ws ∧ ws.map (·.val) = pairs l := by
  have two : (2#usize).val = 2 := rfl
  induction l generalizing s with
  | nil => exact ⟨[],.nil (by simp only [core.slice.iter.IteratorWindows.next,is]; rfl),rfl⟩
  | cons a l ih =>
    cases l with
    | nil => exact ⟨[],.nil (by simp only [core.slice.iter.IteratorWindows.next,is]; rfl),rfl⟩
    | cons b l =>
      obtain ⟨ws,yields,maps⟩ := ih (.from (s.val.drop 1) (by rw [List.length_drop]; exact (Nat.sub_le _ _).trans s.property)) (by simp [is])
      refine ⟨_ :: ws,.cons (by
        change core.slice.iter.IteratorWindows.next _ = _
        unfold core.slice.iter.IteratorWindows.next
        exact ite_eq_left (by simp only [is,two,List.length_cons]; omega)) yields,?_⟩
      simp [maps,pairs,is,two]

private theorem overlapping (s : Slice Place) (pos : 0 < (2#usize).val) :
    ∃ rest, Iterator.any.default (IteratorWindows Place) apart.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1SliceRangeUsizeBool
      ⟨s,2#usize,pos⟩ () = ok (clash s.val,rest) := by
  obtain ⟨ws,yields,maps⟩ := windows_yield s.val s rfl pos
  let key (w : List Place) : Bool := match w with
    | [a,b] => decide (b.start.val < a.end.val)
    | _ => false
  have two : ∀ (l : List Place), ∀ w ∈ pairs l, ∃ a b, w = [a,b] := by
    intro l
    induction l with
    | nil => simp [pairs]
    | cons a l ih =>
      cases l with
      | nil => simp [pairs]
      | cons b l =>
        intro w m
        rcases List.mem_cons.mp m with rfl | m
        · exact ⟨a,b,rfl⟩
        · exact ih w m
  obtain ⟨rest,run,_⟩ := yields.any apart.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1SliceRangeUsizeBool () (fun w => key w.val)
    fun w m => by
      obtain ⟨a,b,is⟩ := two s.val w.val (maps ▸ List.mem_map_of_mem m)
      have zero : Slice.index_usize w 0#usize = ok a := by simp [Slice.index_usize,is]
      have one : Slice.index_usize w 1#usize = ok b := by simp [Slice.index_usize,is]
      simp only [apart.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1SliceRangeUsizeBool.call_mut,zero,one,bind_ok,bind_tc_ok,key,is]
      rfl
  refine ⟨rest,run.trans ?_⟩
  congr 2
  have : ∀ (l : List Place), (pairs l).any key = clash l := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      cases l with
      | nil => rfl
      | cons b l => rw [pairs,clash,List.any_cons,ih]
  rw [← this,← maps,List.any_map]
  rfl

private theorem in_order (l : List Place) (full : ∀ v ∈ l, v.start.val ≤ v.end.val) :
    clash l = false ↔ l.Pairwise fun a b => a.end.val ≤ b.start.val := by
  induction l with
  | nil => simp [clash]
  | cons a l ih =>
    cases l with
    | nil => simp [clash]
    | cons b l =>
      have ih := ih fun v m => full v (List.mem_cons_of_mem _ m)
      simp only [clash,Bool.or_eq_false_iff,decide_eq_false_iff_not,Nat.not_lt,ih]
      constructor
      · intro h
        refine List.pairwise_cons.mpr ⟨fun v m => ?_,h.2⟩
        rcases List.mem_cons.mp m with rfl | m
        · exact h.1
        · have := (List.pairwise_cons.mp h.2).1 v m
          have := full b (by simp); omega
      · intro h
        exact ⟨(List.pairwise_cons.mp h).1 b (by simp),(List.pairwise_cons.mp h).2⟩

/-- By start and then by end. -/
private def below (a b : Place) : Bool := decide (a.start.val < b.start.val ∨ a.start.val = b.start.val ∧ a.end.val < b.end.val)

private theorem ordered : core.slice.Slice.KeyOrder apart.closure.Insts.CoreOpsFunctionFnMutTupleShared1RangeUsizePairUsizeUsize
    (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize) () below := by
  refine ⟨⟨fun r => (r.start,r.end),fun _ => rfl,fun a b => ?_⟩,?_,?_⟩
  · have part (x y : Std.Usize) : core.cmp.impls.PartialOrdUsize.partial_cmp x y = some (compare x.val y.val) := rfl
    obtain ⟨a,s⟩ := a
    obtain ⟨b,t⟩ := b
    change core.cmp.PartialOrd.lt_body (core.tuple.PartialOrdPair.partial_cmp _ _) (a,s) (b,t) = _
    simp only [core.cmp.PartialOrd.lt_body,core.tuple.PartialOrdPair.partial_cmp,below,liftFun2,lift,part,bind_ok,bind_tc_ok]
    rcases Nat.lt_trichotomy a.val b.val with h | h | h
    · simp [Nat.compare_eq_lt.mpr h,h]
    · rcases Nat.lt_trichotomy s.val t.val with k | k | k
      · simp [Nat.compare_eq_eq.mpr h,Nat.compare_eq_lt.mpr k,h,k]
      · simp [Nat.compare_eq_eq.mpr h,Nat.compare_eq_eq.mpr k,h,k]
      · simp [Nat.compare_eq_eq.mpr h,Nat.compare_eq_gt.mpr k,h,show ¬ s.val < t.val by omega]
    · simp [Nat.compare_eq_gt.mpr h,show ¬ a.val < b.val by omega,show ¬ a.val = b.val by omega]
  · intro a b h; simp only [below,decide_eq_true_eq,decide_eq_false_iff_not] at *; omega
  · intro a b c h g; simp only [below,decide_eq_false_iff_not] at *; omega

/-- **The overlap test** accepts only ranges that share no byte, and all such ranges if none is empty. -/
theorem apart_exact (s : Slice Place) (full : ∀ v ∈ s.val, v.start.val ≤ v.end.val) :
    ∃ b out, apart s = ok (b,out) ∧ out.val.Perm s.val ∧ (b = true → s.val.Pairwise Off) ∧
      ((∀ v ∈ s.val, v.start.val < v.end.val) → s.val.Pairwise Off → b = true) := by
  obtain ⟨out,sort,perm,order⟩ := Straight.result (core.slice.Slice.sort_unstable_by_key.spec _ _ s () _ ordered)
  have pos : 0 < (2#usize).val := by decide
  have cut : core.slice.Slice.windows out 2#usize = ok ⟨out,2#usize,pos⟩ := rfl
  obtain ⟨rest,ask⟩ := overlapping out pos
  have full' : ∀ v ∈ out.val, v.start.val ≤ v.end.val := fun v m => full v (perm.mem_iff.mp m)
  have either := perm.pairwise_iff (R := Off) fun h => h.symm
  refine ⟨!clash out.val,out,?_,perm,fun h => ?_,fun nonempty off => ?_⟩
  · unfold apart
    simp only [sort,cut,ask,bind_ok,bind_tc_ok]
    cases clash out.val <;> rfl
  · exact either.mp (((in_order out.val full').mp (by simpa using h)).imp fun h => .inl h)
  · rw [Bool.not_eq_true',in_order out.val full']
    refine (order.and (either.mpr off)).imp_of_mem fun {a b} ma mb h => ?_
    obtain ⟨before,off⟩ := h
    simp only [below,decide_eq_false_iff_not] at before
    have := nonempty b (perm.mem_iff.mp mb)
    rcases off with h | h
    · exact h
    · omega

#print axioms apart_exact

end PlanApart
