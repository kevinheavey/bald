import DrainStep
import PartialLoop

/-! `take_late_references` splits the queue, on the Rust that ships: the entries read after the first provider of their name go to
a list of their own, and both parts keep their order. In GNU ld's order of visits (`ordered`), an entry whose provider is in a group that is read again stays. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
namespace LateRefs
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open AppendRows
open SeedNeeds (Entry)

theorem next_exact {it it' : core.ops.range.Range Std.Usize} {o} (run : core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (o,it')) :
    match o with
    | none => it.end.val ≤ it.start.val ∧ it' = it
    | some i => i = it.start ∧ it.start.val < it.end.val ∧ it'.start.val = it.start.val + 1 ∧ it'.end = it.end := by
  by_cases lt : it.start.val < it.end.val
  · obtain ⟨⟨a,b⟩,run',rfl,v,e⟩ := Straight.result (core.iter.range.IteratorRange.next_Usize_some_spec it lt)
    cases ok_inj (run'.symm.trans run)
    exact ⟨rfl,lt,v,e⟩
  · have : core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (none,it) := by
      simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,lt]
    cases ok_inj (this.symm.trans run)
    exact ⟨by omega,rfl⟩

/-- The entry goes to the list. -/
def goes (ordered : Bool) (q : Entry) : Bool := q.after_provider && !(ordered && q.in_group)

theorem late_exact {ordered : Bool} {q : Entry} {b : Bool}
    (run : bald_resolve_extract_drain.take_late_references.closure.Insts.CoreOpsFunctionFnTupleShared3QueueEntryBool.call ordered q = ok b) : b = goes ordered q := by
  unfold bald_resolve_extract_drain.take_late_references.closure.Insts.CoreOpsFunctionFnTupleShared3QueueEntryBool.call at run
  unfold goes
  cases h : q.after_provider <;> cases ordered <;> cases g : q.in_group <;> rw [h] at run <;> (try rw [g] at run) <;> simpa using run.symm

/-- If `any` finds no such entry, there is none. -/
theorem any_exact {T P : Type} {pred : core.ops.function.FnMut P T Bool} {p : P} {good : T → Bool} (same : ∀ x b p', pred.call_mut p x = ok (b,p') → b = good x ∧ p' = p)
    {it it' : core.slice.iter.Iter T} {b} (start : it.i = 0) (run : core.slice.iter.IteratorSliceIter.any pred it p = ok (b,it')) :
    b = false → ∀ x ∈ it.slice.val, good x = false := by
  unfold core.slice.iter.IteratorSliceIter.any core.iter.traits.iterator.Iterator.any.default at run
  replace run := bound run
  obtain ⟨⟨o,rest⟩,find,run⟩ := run
  cases ok_inj run
  unfold core.iter.traits.iterator.Iterator.find.default at find
  refine PartialLoop.returns (inv := fun s => s.2 = p ∧ s.1.slice = it.slice ∧ ∀ j x, j < s.1.i → it.slice.val[j]? = some x → good x = false)
    (post := fun y => y.1.isSome = false → ∀ x ∈ it.slice.val, good x = false) ?_ ⟨rfl,rfl,fun j x h => by rw [start] at h; omega⟩ find
  rintro ⟨i,p'⟩ r ⟨hp,hs,seen⟩ one
  dsimp only at hp hs seen one
  subst hp
  replace one := bound one
  obtain ⟨⟨o,i1⟩,next,one⟩ := one
  obtain ⟨keeps,ends,gives⟩ := PartialLoop.next_element _ next
  dsimp only at keeps ends gives one
  cases o with
  | none =>
    cases ok_inj one
    intro _ x mem
    obtain ⟨j,lt,rfl⟩ := List.mem_iff_getElem.1 mem
    exact seen j _ (by have := (ends rfl).1; rw [hs] at this; omega) (List.getElem?_eq_getElem lt)
  | some y =>
    replace one := bound one
    obtain ⟨⟨b,p1⟩,call,one⟩ := one
    obtain ⟨rfl,rfl⟩ := same _ _ _ call
    obtain ⟨here,step⟩ := gives y rfl
    cases g : good y with
    | true =>
      rw [g] at one
      cases ok_inj one
      intro h; cases h
    | false =>
      rw [g] at one
      cases ok_inj one
      refine ⟨rfl,keeps.trans hs,fun j x lt at_ => ?_⟩
      dsimp only at lt
      rw [step] at lt
      by_cases e : j = i.i
      · subst e
        rw [hs] at here
        cases Option.some.inj (here.symm.trans at_)
        exact g
      · exact seen j x (by omega) at_

/-- **The split.** -/
theorem split_exact {queue queue' : alloc.vec.Vec Entry} {causes causes' : Causes} {why ordered : Bool} {late}
    (run : bald_resolve_extract_drain.take_late_references queue causes why ordered = ok (late,causes',queue')) :
    queue'.val = queue.val.filter (!goes ordered ·) ∧ late.val.map Prod.fst = queue.val.filter (goes ordered ·) := by
  unfold bald_resolve_extract_drain.take_late_references at run
  replace run := bound run
  obtain ⟨i,made,run⟩ := run
  replace run := bound run
  obtain ⟨⟨b,_⟩,any_,run⟩ := run
  dsimp only at run
  cases b with
  | false =>
    cases ok_inj run
    have start : i.i = 0 ∧ i.slice.val = queue.val := by
      cases ok_inj (show ok _ = ok i from made)
      exact ⟨rfl,by simp [alloc.vec.Vec.deref]⟩
    have none_ := any_exact (good := fun q : Entry => goes ordered q) (fun x b p' call => by
      replace call := bound call
      obtain ⟨c,call,e⟩ := call
      cases ok_inj e
      exact ⟨late_exact call,rfl⟩) start.1 any_ rfl
    rw [start.2] at none_
    refine ⟨(List.filter_eq_self.2 fun q m => by simp [none_ q m]).symm,?_⟩
    exact (List.filter_eq_nil_iff.2 fun q m => by simp [none_ q m]).symm
  | true =>
    replace run := bound run
    obtain ⟨⟨queue1,causes1,late1,kept⟩,looped,run⟩ := run
    have got : queue1.val.take kept.val = queue.val.filter (!goes ordered ·) ∧ late1.val.map Prod.fst = queue.val.filter (goes ordered ·) := by
      clear run
      unfold bald_resolve_extract_drain.take_late_references_loop at looped
      refine PartialLoop.returns (inv := fun s => s.1.end.val = queue.val.length ∧ s.1.start.val ≤ queue.val.length ∧ s.2.1.val.length = queue.val.length ∧ s.2.2.2.2.val ≤ s.1.start.val ∧
          s.2.1.val.take s.2.2.2.2.val = (queue.val.take s.1.start.val).filter (!goes ordered ·) ∧ s.2.1.val.drop s.1.start.val = queue.val.drop s.1.start.val ∧
          s.2.2.2.1.val.map Prod.fst = (queue.val.take s.1.start.val).filter (goes ordered ·))
        (post := fun y => y.1.val.take y.2.2.2.val = queue.val.filter (!goes ordered ·) ∧ y.2.2.1.val.map Prod.fst = queue.val.filter (goes ordered ·)) ?_
        ⟨by simp [alloc.vec.Vec.len],by simp,rfl,by simp,by simp,by simp,by simp⟩ looped
      clear looped
      rintro ⟨it,q1,cs1,l1,k⟩ r ⟨last,le,size,small,front,back,taken⟩ one
      dsimp only at last le size small front back taken one
      unfold bald_resolve_extract_drain.take_late_references_loop.body at one
      replace one := bound one
      obtain ⟨⟨o,it1⟩,next,one⟩ := one
      have step := next_exact next
      cases o with
      | none =>
        cases ok_inj one
        have : it.start.val = queue.val.length := by have := step.1; omega
        rw [this,List.take_length] at front taken
        exact ⟨front,taken⟩
      | some n =>
        obtain ⟨rfl,lt,start,ends⟩ := step
        dsimp only at one
        replace one := bound one
        obtain ⟨q,hq,one⟩ := one
        have hq := PartialLoop.got q hq
        have here : queue.val[it.start.val]? = some q := by
          have := congrArg (·[0]?) back
          simp only [List.getElem?_drop,Nat.add_zero] at this
          rw [← this]; exact hq
        have more : queue.val.take (it.start.val + 1) = queue.val.take it.start.val ++ [q] := by
          rw [List.take_add_one,here]; rfl
        have rest : q1.val.drop (it.start.val + 1) = queue.val.drop (it.start.val + 1) := by
          have := congrArg (List.drop 1) back
          simpa [List.drop_drop] using this
        replace one := bound one
        obtain ⟨cause,_,one⟩ := one
        replace one := bound one
        obtain ⟨b,call,one⟩ := one
        have := late_exact call
        obtain ⟨⟨ord,⟨⟩⟩,me,fb,uc,ap,ig,lo,ea,bl,ex,le'⟩ := q
        have this : b = goes ordered ⟨⟨ord,()⟩,me,fb,uc,ap,ig,lo,ea,bl,ex,le'⟩ := this
        have lt' : it.start.val < queue.val.length := by omega
        cases b with
        | true =>
          dsimp only at one
          simp only [ite_true] at one
          replace one := bound one
          obtain ⟨l2,push,one⟩ := one
          cases ok_inj one
          refine ⟨by rw [ends]; exact last,by dsimp only; omega,size,by dsimp only; omega,?_,?_,?_⟩ <;> dsimp only <;> rw [start]
          · rw [front,more]; simp [← this]
          · exact rest
          · rw [push_val push,List.map_append,taken,more]; simp [← this]
        | false =>
          dsimp only at one
          simp only [Bool.false_eq_true,ite_false] at one
          replace one := bound one
          obtain ⟨⟨old,put⟩,mut_,one⟩ := one
          obtain ⟨_,put_⟩ := PartialLoop.got_mut _ mut_
          dsimp only at put_ one
          replace one := bound one
          obtain ⟨⟨q2,cs2⟩,write,one⟩ := one
          have wrote : ∃ q, q2.val = q1.val.set k.val q ∧ q = ⟨⟨ord,()⟩,me,fb,uc,ap,ig,lo,ea,bl,ex,le'⟩ := by
            cases cause with
            | none => cases ok_inj write; exact ⟨_,put_ _,rfl⟩
            | some c =>
              replace write := bound write
              obtain ⟨⟨_,_⟩,_,write⟩ := write
              cases ok_inj write; exact ⟨_,put_ _,rfl⟩
          obtain ⟨_,wrote,rfl⟩ := wrote
          replace one := bound one
          obtain ⟨k1,add,one⟩ := one
          cases ok_inj one
          have kv : k1.val = k.val + 1 := by
            obtain ⟨z,checked,wraps,v⟩ := Straight.plusSize k 1#usize (by have := queue.property; scalar_tac)
            first
              | exact ok_inj (checked.symm.trans add) ▸ v
              | exact ok_inj (show ok _ = ok k1 from add) ▸ wraps ▸ v
          refine ⟨by rw [ends]; exact last,by dsimp only; omega,by dsimp only; rw [wrote]; simpa using size,by dsimp only; omega,?_,?_,?_⟩ <;> dsimp only <;> rw [start]
          · rw [kv,wrote,List.take_add_one,List.take_set_of_le (Nat.le_refl _),front,more]
            rw [List.getElem?_set_self (by omega)]
            simp [← this]
          · rw [wrote,List.drop_set_of_lt (by omega)]; exact rest
          · rw [taken,more]; simp [← this]
    replace run := bound run
    obtain ⟨q2,cut,run⟩ := run
    replace run := bound run
    obtain ⟨_,_,run⟩ := run
    replace run := bound run
    obtain ⟨_,_,run⟩ := run
    cases ok_inj run
    cases ok_inj (show ok _ = ok queue' from cut)
    simpa using got
/-- In GNU ld's order of visits, a reference whose provider comes earlier waits in the queue only if the scan comes back to the provider's group. -/
theorem ordered_stays {queue queue' : alloc.vec.Vec Entry} {causes causes' : Causes} {why : Bool} {late}
    (run : bald_resolve_extract_drain.take_late_references queue causes why true = ok (late,causes',queue')) : ∀ q ∈ queue'.val, q.after_provider = true → q.in_group = true := by
  intro q mem after
  rw [(split_exact run).1] at mem
  simpa [goes,after] using (List.mem_filter.mp mem).2

#print axioms split_exact
#print axioms ordered_stays
end LateRefs
