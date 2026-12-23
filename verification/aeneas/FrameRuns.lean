import EhFrameRuns
import Straight
import LoopRounds

/-! Threads share `.eh_frame` by runs of records. The check that allows it is exact, and the runs that it allows have no byte
in common. -/
open Aeneas Aeneas.Std Result
open bald_eh_frame_runs
namespace FrameRuns

/-- Offset and length of each record. -/
abbrev Spans := List (Std.U64 × Std.U64)

/-- The implementation of the trait answers from this list. -/
structure Lists {R : Type} (inst : Records R) (records : R) (spans : Spans) : Prop where
  count : ∃ n, inst.count records = ok n ∧ n.val = spans.length
  span : ∀ (i : Std.Usize) p, spans[i.val]? = some p → inst.span records i = ok p

/-- Each record ends before the next one starts, from `at_` to `size`. -/
def Fits (size : Nat) : Nat → Spans → Prop
  | at_, [] => at_ ≤ size
  | at_, p :: ps => at_ ≤ p.1.val ∧ p.1.val+p.2.val < 2^64 ∧ Fits size (p.1.val+p.2.val) ps

instance decide_fits (size : Nat) : ∀ at_ ps, Decidable (Fits size at_ ps)
  | at_, [] => inferInstanceAs (Decidable (at_ ≤ size))
  | at_, p :: ps => by have := decide_fits size (p.1.val+p.2.val) ps; unfold Fits; infer_instance

theorem Fits.bound {size : Nat} : ∀ {at_ ps}, Fits size at_ ps → at_ ≤ size
  | _, [], h => h
  | _, _ :: _, h => by have := h.2.2.bound; have := h.1; omega

theorem Fits.member {size : Nat} : ∀ {at_ ps}, Fits size at_ ps → ∀ (i : Nat) p, ps[i]? = some p →
    at_ ≤ p.1.val ∧ p.1.val+p.2.val ≤ size ∧ p.1.val+p.2.val < 2^64
  | _, [], _, _, _, h => by simp at h
  | _, _ :: _, h, 0, _, e => by
    simp only [List.getElem?_cons_zero,Option.some.injEq] at e; subst e; exact ⟨h.1,h.2.2.bound,h.2.1⟩
  | _, _ :: _, h, i+1, _, e => by
    have := h.2.2.member i _ (by simpa using e); have := h.1; omega

/-- **Different records have no byte in common**, and an earlier record lies before a later one. -/
theorem apart {size : Nat} : ∀ {at_ ps}, Fits size at_ ps → ∀ (i j : Nat) p q, i < j → ps[i]? = some p → ps[j]? = some q →
    p.1.val+p.2.val ≤ q.1.val
  | _, [], _, _, _, _, _, _, h, _ => by simp at h
  | _, _ :: _, _, _, 0, _, _, lt, _, _ => by omega
  | _, _ :: _, h, 0, j+1, _, _, _, hi, hj => by
    simp only [List.getElem?_cons_zero,Option.some.injEq] at hi; subst hi
    exact (h.2.2.member j _ (by simpa using hj)).1
  | _, _ :: _, h, i+1, j+1, _, _, lt, hi, hj => apart h.2.2 i j _ _ (by omega) (by simpa using hi) (by simpa using hj)

theorem sum_checked (x y : Std.U64) : match Std.U64.checked_add x y with
    | some z => x.val+y.val < 2^64 ∧ z.val = x.val+y.val
    | none => ¬x.val+y.val < 2^64 := by
  have := Std.U64.checked_add_bv_spec x y
  cases e : Std.U64.checked_add x y with
  | some z => rw [e] at this; exact ⟨by scalar_tac,this.2.1⟩
  | none => rw [e] at this; simp only at this ⊢; scalar_tac

theorem loop_exact {R : Type} {inst : Records R} {records : R} {spans : Spans} (lists : Lists inst records spans)
    (size : Std.U64) (count : Std.Usize) (is : count.val = spans.length) : ∀ (rest : Spans) (at_ : Std.U64) (i : Std.Usize),
    spans.drop i.val = rest → i.val ≤ spans.length → in_order_loop inst records size count at_ i = ok (decide (Fits size.val at_.val rest))
  | [], at_, i, here, le => by
    have past : ¬i < count := by have := List.drop_eq_nil_iff.mp here; scalar_tac
    refine LoopRounds.last ?_
    simp only [in_order_loop.body,past,ite_false]
    rfl
  | (from_,len) :: ps, at_, i, here, le => by
    have some_ : i.val < spans.length := by
      by_contra out; rw [List.drop_eq_nil_of_le (by omega)] at here; simp at here
    rw [List.drop_eq_getElem_cons some_,List.cons.injEq] at here
    have inside : i < count := by scalar_tac
    have get := lists.span i (from_,len) (by rw [List.getElem?_eq_getElem some_,here.1])
    by_cases early : from_ < at_
    · refine LoopRounds.last ?_
      have no : ¬at_.val ≤ from_.val := by scalar_tac
      simp only [in_order_loop.body,inside,get,uncurry_apply_pair,early,Fits,no,ite_true,bind_ok,false_and,decide_false]
    have yes : at_.val ≤ from_.val := by scalar_tac
    have sum := sum_checked from_ len
    cases e : Std.U64.checked_add from_ len with
    | none =>
      rw [e] at sum
      refine LoopRounds.last ?_
      simp only at sum
      have no : ¬Fits size.val at_.val ((from_,len) :: ps) := fun h => sum h.2.1
      simp only [in_order_loop.body,inside,get,uncurry_apply_pair,early,lift,e,no,ite_true,ite_false,bind_ok,decide_false]
    | some stop =>
      rw [e] at sum
      obtain ⟨n,add,wrap,one⟩ := Straight.plusSize i 1#usize (by scalar_tac)
      have step := LoopRounds.more (body := fun (end1, record1) => in_order_loop.body inst records size count end1 record1)
        (x := (at_,i)) (y := (stop,n)) (by
          have both := And.intro add wrap
          simp only [in_order_loop.body,inside,get,uncurry_apply_pair,early,lift,e,both,ite_true,ite_false,bind_ok])
      have one : n.val = i.val+1 := by simpa using one
      have next := loop_exact lists size count is ps stop n (by rw [one]; exact here.2) (by omega)
      unfold in_order_loop at next ⊢
      rw [step,next]
      congr 1
      simp only [Fits,sum.1,sum.2,yes,true_and]

/-- **The check is exact.** -/
theorem in_order_exact {R : Type} {inst : Records R} {records : R} {spans : Spans} (lists : Lists inst records spans)
    (size : Std.U64) : in_order inst records size = ok (decide (Fits size.val 0 spans)) := by
  obtain ⟨n,run,is⟩ := lists.count
  simp only [in_order,run,bind_ok]
  exact loop_exact lists size n is spans 0#u64 0#usize (by simp) (by simp)

/-- **A run has the next records, and room for exactly their bytes.** All of its records lie inside, and all later ones after it. -/
theorem run_exact {R : Type} {inst : Records R} {records : R} {spans : Spans} (lists : Lists inst records spans)
    (size : Nat) (fits : Fits size 0 spans) (first limit : Std.Usize) (some_ : first.val < spans.length) (more : 0 < limit.val) :
    ∃ r, bald_eh_frame_runs.run inst records first limit = ok r ∧ r.last.val = min (first.val+limit.val) spans.length ∧
      (∃ p, spans[first.val]? = some p ∧ r.start = p.1) ∧ (∃ p, spans[r.last.val-1]? = some p ∧ r.end.val = p.1.val+p.2.val) ∧
      r.start.val ≤ r.end.val ∧ r.end.val ≤ size ∧
      (∀ i p, first.val ≤ i → i < r.last.val → spans[i]? = some p → r.start.val ≤ p.1.val ∧ p.1.val+p.2.val ≤ r.end.val) ∧
      ∀ i p, r.last.val ≤ i → spans[i]? = some p → r.end.val ≤ p.1.val := by
  obtain ⟨n,count,is⟩ := lists.count
  obtain ⟨rest,sub,wrapS,left⟩ := Straight.minusSize n first (by omega)
  obtain ⟨len,choice,few⟩ : ∃ len : Std.Usize, (if rest < limit then ok rest else ok limit) = ok len ∧ len.val = min rest.val limit.val := by
    split <;> rename_i h
    · exact ⟨_,rfl,by scalar_tac⟩
    · exact ⟨_,rfl,by scalar_tac⟩
  obtain ⟨last,add,wrapA,upto⟩ := Straight.plusSize first len (by scalar_tac)
  obtain ⟨prev,less,wrapL,before⟩ := Straight.minusSize last 1#usize (by scalar_tac)
  have before : prev.val = last.val-1 := by simpa using before
  have here := List.getElem?_eq_getElem some_
  have there := List.getElem?_eq_getElem (show last.val-1 < spans.length by omega)
  have ends := fits.member _ _ there
  obtain ⟨stop,sum,wrapE,total⟩ := Straight.plus64 (spans[last.val-1]'(by omega)).1 (spans[last.val-1]'(by omega)).2 (by scalar_tac)
  have inside : ∀ i p, first.val ≤ i → i < last.val → spans[i]? = some p →
      (spans[first.val]).1.val ≤ p.1.val ∧ p.1.val+p.2.val ≤ stop.val := by
    intro i p lo hi at_
    constructor
    · rcases Nat.lt_or_ge first.val i with lt | ge
      · have := apart fits _ _ _ _ lt here at_; omega
      · obtain rfl : i = first.val := by omega
        rw [here] at at_; cases at_; exact Nat.le_refl _
    · rcases Nat.lt_or_ge i (last.val-1) with lt | ge
      · have := apart fits _ _ _ _ lt at_ there; omega
      · obtain rfl : i = last.val-1 := by omega
        rw [there] at at_; cases at_; omega
  refine ⟨⟨last,(spans[first.val]).1,stop⟩,?_,by simp only; omega,⟨_,here,rfl⟩,⟨_,there,total⟩,?_,by simp only; omega,inside,?_⟩
  · have a : inst.span records first = ok ((spans[first.val]).1,(spans[first.val]).2) := lists.span first _ here
    have b : inst.span records prev = ok ((spans[last.val-1]'(by omega)).1,(spans[last.val-1]'(by omega)).2) :=
      lists.span prev _ (by rw [before]; exact there)
    -- Without overflow checks the translation wraps.
    have both := And.intro (And.intro (And.intro sub wrapS) (And.intro add wrapA)) (And.intro (And.intro less wrapL) (And.intro sum wrapE))
    have pure_ {α : Type} (x : α) : lift x = ok x := rfl
    have all := And.intro both @pure_
    simp only [bald_eh_frame_runs.run,uncurry_apply_pair,count,bind_ok,choice,a,b,all]
  · have := inside first.val _ (Nat.le_refl _) (by omega) here
    simp only; omega
  · intro i p ge at_
    have ge : last.val ≤ i := ge
    have := apart fits _ _ _ _ (show last.val-1 < i by omega) there at_
    simp only; omega

#print axioms in_order_exact
#print axioms run_exact
#print axioms apart
end FrameRuns
