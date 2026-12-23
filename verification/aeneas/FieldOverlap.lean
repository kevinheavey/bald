import InputPatchRelocs
import PairSort
import Straight

/-! The overlap test for relocation fields. An ordered list is answered in one pass, and any other is sorted
first. Both say whether any two fields overlap. -/
open Aeneas Aeneas.Std Result ControlFlow
open core.iter.traits.iterator bald_input_patch_relocs bald_input_patch_relocs.bald_input_cache_fingerprint
namespace FieldOverlap
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Field := Std.U64 × Std.U64

/-- One of the fields ends before the other starts. -/
def Clear (a b : Field) : Prop := a.1.val + a.2.val ≤ b.1.val ∨ b.1.val + b.2.val ≤ a.1.val

instance (a b : Field) : Decidable (Clear a b) := by unfold Clear; infer_instance

theorem Clear.symm {a b : Field} (h : Clear a b) : Clear b a := Or.symm h

/-- Each field ends before the next starts. -/
def chained : List Field → Bool
  | a :: b :: rest => decide (a.1.val + a.2.val ≤ b.1.val) && chained (b :: rest)
  | _ => true

def pairs : List Field → List (List Field)
  | a :: b :: rest => [a,b] :: pairs (b :: rest)
  | _ => []

theorem chained_pairwise (l : List Field) (h : chained l = true) : l.Pairwise fun a b => a.1.val + a.2.val ≤ b.1.val := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      simp only [chained,Bool.and_eq_true,decide_eq_true_eq] at h
      have tail := ih h.2
      refine List.pairwise_cons.mpr ⟨fun c m => ?_,tail⟩
      rcases List.mem_cons.mp m with rfl | m
      · exact h.1
      · have := (List.pairwise_cons.mp tail).1 c m; omega

theorem pairwise_chained (l : List Field) (h : l.Pairwise fun a b => a.1.val + a.2.val ≤ b.1.val) : chained l = true := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      have h := List.pairwise_cons.mp h
      simp only [chained,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨h.1 b (by simp),ih h.2⟩

/-- Sorting decides the question by neighbours alone. -/
theorem sorted_answer (all out : List Field) (perm : out.Perm all) (order : out.Pairwise fun a b => a.1.val ≤ b.1.val)
    (wide : ∀ a ∈ all, 0 < a.2.val) : chained out = decide (all.Pairwise Clear) := by
  rw [Bool.eq_iff_iff,decide_eq_true_eq,← perm.pairwise_iff (fun h => Clear.symm h)]
  constructor
  · intro h; exact (chained_pairwise out h).imp fun h => .inl h
  · intro h
    apply pairwise_chained
    refine (h.and order).imp_of_mem fun {a b} _ mb h => ?_
    have := wide b (perm.mem_iff.mp mb)
    rcases h with ⟨h | h,o⟩ <;> omega

theorem windows (s : Slice Field) (l : List Field) (is : s.val = l) (h : 0 < (2#usize : Std.Usize).val) :
    ∃ ws, (IteratorWindows Field).Yields ⟨s,2#usize,h⟩ ws ∧ ws.map (·.val) = pairs l := by
  induction l generalizing s with
  | nil =>
    refine ⟨[],.nil (t := ⟨s,2#usize,h⟩) ?_,rfl⟩
    simp [core.slice.iter.IteratorWindows.next,is]
  | cons a l ih =>
    cases l with
    | nil =>
      refine ⟨[],.nil (t := ⟨s,2#usize,h⟩) ?_,rfl⟩
      simp [core.slice.iter.IteratorWindows.next,is]
    | cons b l =>
      have cap := s.property
      rw [is] at cap
      simp only [List.length_cons] at cap
      obtain ⟨ws,walk,vals⟩ := ih (.from (b :: l) (by simp only [List.length_cons]; omega)) (by simp)
      refine ⟨.from [a,b] (by simp only [List.length_cons,List.length_nil]; omega) :: ws,.cons (t := ⟨.from (b :: l) (by simp only [List.length_cons]; omega),2#usize,h⟩) ?_ walk,by simp [vals,pairs]⟩
      simp [core.slice.iter.IteratorWindows.next,is]

/-- What the closure answers for a pair. -/
def apart (s : Slice Field) : Bool := chained s.val

theorem pairs_all (l : List Field) (ws : List (Slice Field)) (vals : ws.map (·.val) = pairs l) : ws.all apart = chained l := by
  have h : ws.all apart = (pairs l).all chained := by rw [← vals,List.all_map]; rfl
  rw [h]
  clear h vals
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l => simp only [pairs,List.all_cons,ih]; simp [chained]

variable {I : Type} (it : Iterator I Field) (cl : core.clone.Clone I)

theorem neighbours (s : Slice Field) (room : ∀ a ∈ s.val, a.1.val + a.2.val ≤ Std.U64.max) :
    ∃ w j, core.slice.Slice.windows s 2#usize = ok w ∧
      Iterator.all.default (IteratorWindows Field)
        (fields.independent.closure.Insts.CoreOpsFunctionFnMutTupleShared0SlicePairU64U64Bool it cl) w () = ok (chained s.val,j) := by
  have two : 0 < (2#usize : Std.Usize).val := by decide
  obtain ⟨ws,walk,vals⟩ := windows s s.val rfl two
  have inside (l : List Field) : ∀ p ∈ pairs l, ∃ a b, p = [a,b] ∧ a ∈ l := by
    induction l with
    | nil => simp [pairs]
    | cons a l ih =>
      cases l with
      | nil => simp [pairs]
      | cons b l =>
        intro p m
        rcases List.mem_cons.mp m with rfl | m
        · exact ⟨a,b,rfl,by simp⟩
        · obtain ⟨x,y,e,mx⟩ := ih p m; exact ⟨x,y,e,by simp [mx]⟩
  obtain ⟨j,run,_⟩ := walk.find (fields.independent.closure.Insts.CoreOpsFunctionFnMutTupleShared0SlicePairU64U64Bool it cl).negate ()
    (fun w => !apart w) (fun w m => by
      obtain ⟨a,b,e,ma⟩ := inside s.val w.val (vals ▸ List.mem_map_of_mem m)
      obtain ⟨z,zr,zw,zv⟩ := Straight.plus64 a.1 a.2 (room a ma)
      have r0 : Slice.index_usize w 0#usize = ok a := by simp [Slice.index_usize,e]
      have r1 : Slice.index_usize w 1#usize = ok b := by simp [Slice.index_usize,e]
      have call : fields.independent.closure.Insts.CoreOpsFunctionFnMutTupleShared0SlicePairU64U64Bool.call_mut it cl () w = ok (apart w,()) := by
        refine (Straight.pass r0 _).trans ((Straight.pass (x := z) (by first | exact zr | exact congrArg ok zw) _).trans ((Straight.pass r1 _).trans ?_))
        simp only [apart,e,chained,Bool.and_true,UScalar.le_equiv,zv]
        cases b; rfl
      exact (Straight.pass call _).trans rfl)
  refine ⟨_,j,dite_eq_left two,?_⟩
  refine (Straight.pass run _).trans ?_
  rw [← pairs_all s.val ws vals]
  refine congrArg (fun b => ok (b,j)) ?_
  rw [Bool.eq_iff_iff]; simp

theorem scan (all : List Field) (ranges : I) (whole : it.Yields ranges all) (cap : all.length ≤ Std.Usize.max)
    (wide : ∀ a ∈ all, 0 < a.2.val) (room : ∀ a ∈ all, a.1.val + a.2.val ≤ Std.U64.max) {iter : I} {rest : List Field} (walk : it.Yields iter rest) :
    ∀ (pre : List Field) (stop : Std.U64), all = pre ++ rest → pre.Pairwise Clear → (∀ a ∈ pre, a.1.val + a.2.val ≤ stop.val) →
      fields.independent_loop it cl iter ranges stop = ok (decide (all.Pairwise Clear)) := by
  induction walk with
  | nil step =>
    intro pre stop is clear _
    have body : fields.independent_loop.body it cl ranges _ stop = ok (.done true) := (Straight.pass step _).trans rfl
    unfold fields.independent_loop
    rw [loop.eq_def]; simp only [body,bind_ok]
    rw [is,List.append_nil,decide_eq_true clear]
  | @cons s t x xs step tail ih =>
    intro pre stop is clear past
    have mem : x ∈ all := by rw [is]; simp
    by_cases before : x.1.val < stop.val
    · obtain ⟨v,got,vals⟩ := whole.collect cap
      obtain ⟨out,sorted,perm,order⟩ := PairSort.sorts (Pair.Insts.CoreCmpOrd core.cmp.OrdU64 core.cmp.OrdU64) PairSort.pair_lt_default v.slice
      have perm : out.val.Perm all := vals ▸ perm
      obtain ⟨w,j,cut,run⟩ := neighbours it cl out (fun a m => room a (perm.mem_iff.mp m))
      have body : fields.independent_loop.body it cl ranges s stop = ok (.done (chained out.val)) := by
        refine (Straight.pass step _).trans ?_
        dsimp only [uncurry]
        rw [ite_eq_left ((UScalar.lt_equiv _ _).mpr before)]
        refine (Straight.pass got _).trans ((Straight.pass rfl _).trans ((Straight.pass sorted _).trans ?_))
        have same : alloc.vec.Vec.deref (⟨out⟩ : alloc.vec.Vec Field) = out := by
          apply Slice.ext; simp [alloc.vec.Vec.deref]; rfl
        change (core.slice.Slice.windows (alloc.vec.Vec.deref (⟨out⟩ : alloc.vec.Vec Field)) 2#usize >>= _) = _
        rw [same]
        exact (Straight.pass cut _).trans ((Straight.pass run _).trans rfl)
      unfold fields.independent_loop
      rw [loop.eq_def]; simp only [body,bind_ok]
      rw [sorted_answer all out.val perm order wide]
    · obtain ⟨z,zr,zw,zv⟩ := Straight.plus64 x.1 x.2 (room x mem)
      have body : fields.independent_loop.body it cl ranges s stop = ok (.cont (t,z)) := by
        refine (Straight.pass step _).trans ?_
        dsimp only [uncurry]
        rw [ite_eq_right (fun h => before ((UScalar.lt_equiv _ _).mp h))]
        exact Straight.pass (x := z) (by first | exact zr | exact congrArg ok zw) _
      have run := ih (pre ++ [x]) z (by rw [is]; simp)
        (List.pairwise_append.mpr ⟨clear,List.pairwise_singleton _ _,fun a ma b mb => by
          rw [List.mem_singleton] at mb; subst mb
          have := past a ma; exact .inl (by omega)⟩)
        (fun a ma => by
          rcases List.mem_append.mp ma with ma | ma
          · have := past a ma; omega
          · rw [List.mem_singleton] at ma; subst ma; omega)
      unfold fields.independent_loop at run ⊢
      rw [loop.eq_def]; simp only [body,bind_ok]; exact run

/-- For any number of fields, the answer is whether no two of them overlap. -/
theorem overlap_exact (all : List Field) (ranges : I) (whole : it.Yields ranges all) (cap : all.length ≤ Std.Usize.max)
    (wide : ∀ a ∈ all, 0 < a.2.val) (room : ∀ a ∈ all, a.1.val + a.2.val ≤ Std.U64.max) (same : cl.clone ranges = ok ranges) :
    fields.independent it cl ranges = ok (decide (all.Pairwise Clear)) :=
  (Straight.pass same _).trans (scan it cl all ranges whole cap wide room whole [] 0#u64 rfl .nil (by simp))

#print axioms overlap_exact
end FieldOverlap
