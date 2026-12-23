import PeWritePlan
import Straight

/-! The section that an address belongs to: of the numbered ones that hold it, the one that starts first, and the first in
the list if several start there. Merged ranges share the number of the section they went into. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_write_plan
open core.iter.traits.iterator
namespace SectionAt
set_option linter.unusedSimpArgs false

/-- A numbered section holds the address. The end is that of unbounded numbers. -/
def Holds (s : OutSec) (rva : Std.U64) : Prop :=
  s.number.isSome = true ∧ s.rva.val ≤ rva.val ∧ rva.val < s.rva.val + s.size.val

instance (s : OutSec) (rva : Std.U64) : Decidable (Holds s rva) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

abbrev Row := Std.Usize × OutSec

/-- Row `a` starts before `b`, or with it and is not after it in the list. -/
def Before (a b : Row) : Prop := a.2.rva.val < b.2.rva.val ∨ a.2.rva.val = b.2.rva.val ∧ a.1.val ≤ b.1.val

private theorem before_trans {a b c : Row} (x : Before a b) (y : Before b c) : Before a c := by
  unfold Before at *; omega

private theorem order (a b : Std.U64) : core.cmp.impls.OrdU64.cmp a b = compare a.val b.val := rfl

/-- `min_by_key` keeps the first of the least, for rows in the order of the list. -/
private theorem least {I : Type} (it : Iterator I Row) (fn : core.ops.function.FnMut Unit Row Std.U64)
    (call : ∀ x, fn.call_mut () x = ok (x.2.rva,())) (i : I) (xs : List Row) (h : it.Yields i xs)
    (sorted : xs.Pairwise (·.1.val < ·.1.val)) :
    ∃ r, Iterator.min_by_key.default it core.cmp.OrdU64 fn i () = ok r ∧
      match r with
      | none => xs = []
      | some m => m ∈ xs ∧ ∀ x ∈ xs, Before m x := by
  cases h with
  | nil stop => exact ⟨none,by simp [Iterator.min_by_key.default,stop],rfl⟩
  | @cons _ t m xs next rest =>
    let body := fun (p : I × (Std.U64 × Row) × Unit) => (do
      let (i,best,f) := p
      let (item,i) ← it.next i
      match item with
      | none => ok (.done (some best.2))
      | some x =>
        let (k,f) ← fn.call_mut f x
        let order ← core.cmp.OrdU64.cmp best.1 k
        match order with
        | Ordering.gt => ok (.cont (i,(k,x),f))
        | _ => ok (.cont (i,best,f)) : Result (ControlFlow (I × (Std.U64 × Row) × Unit) (Option Row)))
    have go : ∀ (xs : List Row) (j : I) (m : Row), it.Yields j xs → (m :: xs).Pairwise (·.1.val < ·.1.val) →
        ∃ r, loop body (j,(m.2.rva,m),()) = ok (some r) ∧ (r = m ∨ r ∈ xs) ∧ Before r m ∧ ∀ x ∈ xs, Before r x := by
      intro xs
      induction xs with
      | nil =>
        intro j m h _
        cases h with
        | nil stop =>
          refine ⟨m,?_,.inl rfl,.inr ⟨rfl,Nat.le_refl _⟩,by simp⟩
          rw [loop.eq_def]
          have : body (j,(m.2.rva,m),()) = ok (.done (some m)) := by simp only [body,uncurry,stop,bind_ok]
          simp only [this,bind_ok]
      | cons x xs ih =>
        intro j m h sorted
        obtain ⟨first,later⟩ := List.pairwise_cons.mp sorted
        obtain ⟨_,rest_sorted⟩ := List.pairwise_cons.mp later
        have mx := first x (by simp)
        cases h with
        | @cons _ t _ _ next rest =>
          by_cases c : x.2.rva.val < m.2.rva.val
          · obtain ⟨r,run,mem,low,all⟩ := ih t x rest later
            refine ⟨r,?_,?_,before_trans low (.inl c),?_⟩
            · rw [loop.eq_def]
              have : body (j,(m.2.rva,m),()) = ok (.cont (t,(x.2.rva,x),())) := by
                simp only [body,uncurry,next,bind_ok,call,order,Nat.compare_eq_gt.mpr c]
              simp only [this,bind_ok]; exact run
            · rcases mem with rfl | mem <;> simp [*]
            · intro y hy
              rcases List.mem_cons.mp hy with rfl | hy
              · exact low
              · exact all y hy
          · obtain ⟨r,run,mem,low,all⟩ := ih t m rest
              (List.pairwise_cons.mpr ⟨fun y hy => first y (by simp [hy]),rest_sorted⟩)
            refine ⟨r,?_,?_,low,?_⟩
            · rw [loop.eq_def]
              have : body (j,(m.2.rva,m),()) = ok (.cont (t,(m.2.rva,m),())) := by
                simp only [body,uncurry,next,bind_ok,call,order]
                rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt c) with h | h
                · rw [Nat.compare_eq_lt.mpr h]
                · rw [Nat.compare_eq_eq.mpr h]
              simp only [this,bind_ok]; exact run
            · rcases mem with rfl | mem <;> simp [*]
            · intro y hy
              rcases List.mem_cons.mp hy with rfl | hy
              · exact before_trans low (by unfold Before; omega)
              · exact all y hy
    obtain ⟨r,run,mem,low,all⟩ := go xs t m rest sorted
    refine ⟨some r,?_,?_,?_⟩
    · refine (Straight.pass next _).trans ((Straight.pass (call m) _).trans (Eq.trans ?_ run))
      change loop _ (t,(m.2.rva,m),()) = _
      congr 1
      funext ⟨j,b,e⟩
      change (it.next j >>= _) = (it.next j >>= _)
      congr 1
      funext ⟨o,j⟩
      cases o with
      | none => rfl
      | some x =>
        change (fn.call_mut e x >>= _) = (fn.call_mut e x >>= _)
        congr 1
    · rcases mem with rfl | mem <;> simp [*]
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact low
      · exact all y hy

/-- Enumerating a slice yields each section with its place. -/
private theorem rows (s : Slice OutSec) (n : Nat) : ∀ (i : Std.Usize), s.val.length - i.val = n → i.val ≤ s.val.length →
    ∃ xs : List Row, (IteratorEnumerate (IteratorSliceIter OutSec)).Yields ⟨⟨s,i.val⟩,i⟩ xs ∧
      (∀ x : Row, x ∈ xs ↔ i.val ≤ x.1.val ∧ s.val[x.1.val]? = some x.2) ∧ xs.Pairwise (·.1.val < ·.1.val) := by
  induction n with
  | zero =>
    intro i left _
    refine ⟨[],.nil (t := ⟨⟨s,i.val⟩,i⟩) ?_,?_,.nil⟩
    · change core.iter.adapters.enumerate.IteratorEnumerate.next _ _ = _
      simp [core.iter.adapters.enumerate.IteratorEnumerate.next,core.slice.iter.IteratorSliceIter.next,
        show ¬ i.val < s.val.length by omega]
    · intro x
      simp only [List.not_mem_nil,false_iff,not_and]
      intro h
      rw [List.getElem?_eq_none (by omega)]; simp
  | succ n ih =>
    intro i left le
    have lt : i.val < s.val.length := by omega
    have top := s.property
    obtain ⟨j,add,_,jv⟩ := Straight.plusSize i 1#usize (by change i.val + 1 ≤ _; omega)
    have jv : j.val = i.val + 1 := jv
    obtain ⟨xs,yields,mem,sorted⟩ := ih j (by omega) (by omega)
    refine ⟨(i,s.val[i.val]) :: xs,.cons (t := ⟨⟨s,j.val⟩,j⟩) ?_ yields,?_,List.pairwise_cons.mpr ⟨?_,sorted⟩⟩
    · change core.iter.adapters.enumerate.IteratorEnumerate.next _ _ = _
      simp [core.iter.adapters.enumerate.IteratorEnumerate.next,core.slice.iter.IteratorSliceIter.next,lt,add,jv]
      rfl
    · intro x
      rw [List.mem_cons,mem]
      constructor
      · rintro (rfl | ⟨h,k⟩)
        · exact ⟨Nat.le_refl _,by simp [lt]⟩
        · exact ⟨by omega,k⟩
      · rintro ⟨h,k⟩
        by_cases e : x.1.val = i.val
        · left
          have e' : x.1 = i := UScalar.eq_of_val_eq e
          rw [e,List.getElem?_eq_getElem lt,Option.some.injEq] at k
          exact Prod.ext e' k.symm
        · exact .inr ⟨by omega,k⟩
    · intro x hx
      have := ((mem x).mp hx).1
      change i.val < x.1.val; omega

theorem section_exact (sections : Slice OutSec) (rva : Std.U64) (few : sections.val.length ≤ Std.U32.max) :
    ∃ r, section_at_rva sections rva = ok r ∧
      match r with
      | none => ∀ s ∈ sections.val, ¬ Holds s rva
      | some id => ∃ s, sections.val[(id : Std.U32).val]? = some s ∧ Holds s rva ∧
          ∀ (j : Nat) (t : OutSec), sections.val[j]? = some t → Holds t rva →
            s.rva.val < t.rva.val ∨ s.rva.val = t.rva.val ∧ (id : Std.U32).val ≤ j := by
  obtain ⟨xs,yields,mem,sorted⟩ := rows sections _ 0#usize rfl (Nat.zero_le _)
  have test : ∀ x : Row, section_at_rva.closure.Insts.CoreOpsFunctionFnMutTupleShared3PairUsizeShared1OutSecBool.call_mut rva x =
      ok (decide (Holds x.2 rva),rva) := by
    rintro ⟨i,s⟩
    unfold section_at_rva.closure.Insts.CoreOpsFunctionFnMutTupleShared3PairUsizeShared1OutSecBool.call_mut Holds
    have n : core.option.Option.is_some s.number = s.number.isSome := by cases s.number <;> rfl
    simp only [uncurry,n]
    by_cases a : s.number.isSome = true
    · by_cases b : s.rva.val ≤ rva.val
      · obtain ⟨d,sub,wrap,dv⟩ := Straight.minus64 rva s.rva b
        have b' : s.rva ≤ rva := b
        simp only [a,b',ite_true,sub,wrap,lift,bind_ok,bind_tc_ok]
        have e : d < s.size ↔ rva.val < s.rva.val + s.size.val := by
          change d.val < s.size.val ↔ _; omega
        simp [e,b]
      · have b' : ¬ s.rva ≤ rva := b
        simp [a,b,b']
    · simp [a]
  have kept := yields.filter section_at_rva.closure.Insts.CoreOpsFunctionFnMutTupleShared3PairUsizeShared1OutSecBool rva
    (fun x => decide (Holds x.2 rva)) (fun x _ => test x)
  obtain ⟨r,run,best⟩ := least _ section_at_rva.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2PairUsizeShared1OutSecU64
    (fun _ => rfl) _ _ kept (sorted.sublist List.filter_sublist)
  have start : section_at_rva sections rva = (do
      core.option.Option.map section_at_rva.closure_2.Insts.CoreOpsFunctionFnOnceTuplePairUsizeShared1OutSecOutputSectionId r ()) := by
    unfold section_at_rva
    have run' := run
    simp only [show (0#usize : Std.Usize).val = 0 from rfl] at run'
    simp only [core.slice.Slice.iter,Iterator.enumerate.trait_default,Iterator.enumerate.default,Iterator.filter.default,run',bind_ok]
  rw [start]
  cases r with
  | none =>
    refine ⟨none,rfl,?_⟩
    intro s hs holds
    obtain ⟨i,lt,rfl⟩ := List.getElem_of_mem hs
    have top := sections.property
    have here : ((Usize.ofNatCore i (by scalar_tac),sections.val[i]) : Row) ∈ xs :=
      (mem _).mpr ⟨Nat.zero_le _,by simp [lt]⟩
    have : ((Usize.ofNatCore i (by scalar_tac),sections.val[i]) : Row) ∈ xs.filter (fun x => decide (Holds x.2 rva)) :=
      List.mem_filter.mpr ⟨here,by simpa using holds⟩
    rw [best] at this
    simp at this
  | some m =>
    obtain ⟨i,s⟩ := m
    obtain ⟨inside,first⟩ := best
    obtain ⟨there,holds⟩ := List.mem_filter.mp inside
    have at_ := ((mem _).mp there).2
    have lt : i.val < sections.val.length := (List.getElem?_eq_some_iff.mp at_).1
    have small : i.val ≤ Std.U32.max := by change i.val < _ at lt; omega
    have iv : (UScalar.cast .U32 i).val = i.val := by
      rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt; have := U32.max_eq; simp; omega
    have top : i ≤ UScalar.cast .Usize core.num.U32.MAX := by
      have e : (UScalar.cast .Usize core.num.U32.MAX).val = Std.U32.max := by
        have v : core.num.U32.MAX.val = Std.U32.max := by simp [core.num.U32.MAX,U32.max_eq,U32.rMax]
        rw [UScalar.cast_val_eq,v]
        apply Nat.mod_eq_of_lt
        have := U32.max_eq
        change _ < 2 ^ System.Platform.numBits
        rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
      change i.val ≤ _; rw [e]; exact small
    refine ⟨some (UScalar.cast .U32 i),?_,s,by rw [iv]; exact at_,by simpa using holds,?_⟩
    · simp only [core.option.Option.map,section_at_rva.closure_2.Insts.CoreOpsFunctionFnOnceTuplePairUsizeShared1OutSecOutputSectionId.call_once,
        uncurry,bald_pe_write_types.OutputSectionId.from_usize_unchecked,lift,bind_ok,bind_tc_ok,Straight.holds _ top]
    · intro j t ht holds
      have top := sections.property
      have jlt : j < sections.val.length := (List.getElem?_eq_some_iff.mp ht).1
      have jm : ((Usize.ofNatCore j (by scalar_tac),t) : Row) ∈ xs.filter (fun x => decide (Holds x.2 rva)) :=
        List.mem_filter.mpr ⟨(mem _).mpr ⟨Nat.zero_le _,by simpa using ht⟩,by simpa using holds⟩
      have := first _ jm
      simpa [Before,iv] using this

#print axioms section_exact
end SectionAt
