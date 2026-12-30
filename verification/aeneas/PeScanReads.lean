import PeScanTurn

/-! The names that the files of one visit define and ask for, as Bald's walk for GNU ld takes them from the ends of two lists. -/
open Aeneas Aeneas.Std Result bald_pe_extract_scan
namespace PeScanRust
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

/-- A name and the visit in which something says it. -/
abbrev Said := Std.U64 × Std.Usize

/-- The last visit comes first. -/
def Down (l : List Said) : Prop := l.Pairwise fun a b => b.1.val ≤ a.1.val

section
variable {F S D C R A : Type} {li : core.ops.function.FnMut F ((Std.Usize × Std.U64) × Std.Usize × bald_archive_extract.Frontier) (core.result.Result S anyhow.Error)}
  {si : bald_archive_extract.SymbolIds S} {di : core.ops.function.FnMut D Std.Usize (Option (Std.Usize × Std.U64))}
  {ci : core.ops.function.FnMut C ((Std.Usize × Std.U64) × Std.Usize) Std.U64} {ri : core.ops.function.FnMut R (Std.Usize × (Std.Usize × Std.U64)) (Option (Std.Usize × Std.U64))}
  {ai : core.ops.function.FnMut A (Std.Usize × (Std.Usize × Std.U64)) (Option (Std.Usize × Std.U64))}

theorem next_said {v w : alloc.vec.Vec Said} {event e : Std.U64} {o : Option Std.Usize}
    (h : (core.iter.sources.from_fn.FromFn.Insts.CoreIterTraitsIteratorIterator (walk.extend_with_retry.closure_3.Insts.CoreOpsFunctionFnMutTupleOptionUsize li si di ci ri ai)).next (v,event) = ok (o,(w,e))) :
    e = event ∧ (o = none ∧ w = v ∧ (∀ l x, v.val = l ++ [x] → x.1 ≠ event) ∨ ∃ id, o = some id ∧ v.val = w.val ++ [(event,id)]) := by
  obtain ⟨⟨o1,c1,back⟩,h,rest⟩ := bind_ok.mp h
  cases same rest
  unfold walk.extend_with_retry.closure_3.Insts.CoreOpsFunctionFnMutTupleOptionUsize.call_mut at h
  obtain ⟨o1,last,h⟩ := bind_ok.mp h
  cases same last
  obtain ⟨o2,filter,h⟩ := bind_ok.mp h
  obtain ⟨none_,some_⟩ := last_ok v.val
  have el : (alloc.vec.Vec.deref v).val.getLast? = v.val.getLast? := by simp [alloc.vec.Vec.deref]
  rw [el] at filter
  cases l : v.val.getLast? with
  | none =>
    rw [l] at filter
    cases same filter
    obtain ⟨_,b,h⟩ := bind_ok.mp h
    cases same b
    obtain ⟨_,b,h⟩ := bind_ok.mp h
    cases same b
    cases same h
    exact ⟨rfl,.inl ⟨rfl,rfl,fun l x e => by rw [none_ ‹_›] at e; simp at e⟩⟩
  | some x =>
    obtain ⟨r,er⟩ := some_ x l
    rw [l] at filter
    obtain ⟨b,test,filter⟩ := bind_ok.mp filter
    have test : b = decide (x.1 = event) := (same test).symm
    cases b with
    | false =>
      cases same filter
      obtain ⟨_,b,h⟩ := bind_ok.mp h
      cases same b
      obtain ⟨_,b,h⟩ := bind_ok.mp h
      cases same b
      cases same h
      refine ⟨rfl,.inl ⟨rfl,rfl,fun l y e => ?_⟩⟩
      rw [er] at e
      obtain ⟨_,e⟩ := List.append_inj' e rfl
      cases e
      simpa using test
    | true =>
      cases same filter
      obtain ⟨_,b,h⟩ := bind_ok.mp h
      cases same b
      obtain ⟨⟨o3,v1⟩,pop,h⟩ := bind_ok.mp h
      obtain ⟨o4,map,h⟩ := bind_ok.mp h
      cases same h
      have ⟨taken,less⟩ : o3 = v.val.getLast? ∧ w.val = v.val.dropLast := by
        obtain ⟨r,run,a,b⟩ := Straight.result (alloc.vec.Vec.pop_spec v)
        cases same (run.symm.trans pop)
        exact ⟨a,b⟩
      rw [l] at taken
      subst taken
      obtain ⟨_,b,map⟩ := bind_ok.mp map
      cases same b
      cases same map
      obtain ⟨x1,x2⟩ := x
      obtain rfl : x1 = event := by simpa using test
      exact ⟨rfl,.inr ⟨x2,rfl,by rw [less,er]; simp⟩⟩

/-- The names of this visit are taken from the end of the list. -/
theorem said_ok : ∀ {v w : alloc.vec.Vec Said} {event e : Std.U64} {ids : List Std.Usize},
    Ends (core.iter.sources.from_fn.FromFn.Insts.CoreIterTraitsIteratorIterator (walk.extend_with_retry.closure_3.Insts.CoreOpsFunctionFnMutTupleOptionUsize li si di ci ri ai)).next (v,event) ids (w,e) →
      v.val = w.val ++ (ids.map (event,·)).reverse ∧ ∀ l x, w.val = l ++ [x] → x.1 ≠ event := by
  intro v w event e ids h
  generalize is : (v,event) = a at h
  generalize out : (w,e) = b at h
  induction h generalizing v with
  | done h =>
    subst is out
    rcases (next_said h).2 with ⟨_,rfl,no⟩ | ⟨_,bad,_⟩
    · exact ⟨by simp,no⟩
    · cases bad
  | @more _ it1 _ x xs h _ ih =>
    subst is out
    obtain ⟨u,e'⟩ := it1
    obtain ⟨rfl,⟨bad,_⟩ | ⟨id,same_,put⟩⟩ := next_said h
    · cases bad
    · cases same_
      obtain ⟨all,no⟩ := ih rfl rfl
      exact ⟨by rw [put,all]; simp,no⟩

theorem take_while {T : Type} (f : T → Bool) : ∀ l : List T, l.take (l.takeWhile f).length = l.takeWhile f ∧ l.drop (l.takeWhile f).length = l.dropWhile f ∧ ∀ x ∈ l.takeWhile f, f x = true
  | [] => by simp
  | y::l => by
    obtain ⟨a,b,c⟩ := take_while f l
    cases h : f y with
    | true => simp [List.takeWhile_cons,List.dropWhile_cons,h,a,b]; exact fun x m => c x m
    | false => simp [List.takeWhile_cons,List.dropWhile_cons,h]

/-- What is said in later visits comes first. -/
theorem cut_ok {v : alloc.vec.Vec Said} {event : Std.U64} {first : Std.Usize} (down : Down v.val)
    (h : core.slice.Slice.partition_point (walk.extend_with_retry.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1PairU64UsizeBool li si di ci ri ai) (alloc.vec.Vec.deref v) event = ok first) :
    (∀ p ∈ v.val.take first.val, event.val < p.1.val) ∧ ∀ p ∈ v.val.drop first.val, p.1.val ≤ event.val := by
  let cut := (v.val.takeWhile fun p => decide (event.val < p.1.val)).length
  have split := List.takeWhile_append_dropWhile (p := fun p : Said => decide (event.val < p.1.val)) (l := v.val)
  have small : ∀ p ∈ v.val.dropWhile fun p => decide (event.val < p.1.val), p.1.val ≤ event.val := by
    cases e : v.val.dropWhile fun p => decide (event.val < p.1.val) with
    | nil => simp
    | cons x l =>
      have no : ¬event.val < x.1.val := by
        have := List.head?_dropWhile_not (fun p : Said => decide (event.val < p.1.val)) v.val
        rw [e] at this; simpa using this
      have down' : Down (x::l) := by rw [← e]; exact down.sublist (List.dropWhile_sublist _)
      intro p mp
      rcases List.mem_cons.mp mp with rfl | mp
      · omega
      · have := List.rel_of_pairwise_cons down' mp; omega
  have is : v.val.take cut = (v.val.takeWhile fun p => decide (event.val < p.1.val)) ∧ v.val.drop cut = v.val.dropWhile fun p => decide (event.val < p.1.val) :=
    ⟨(take_while _ _).1,(take_while _ _).2.1⟩
  have big : ∀ p ∈ v.val.take cut, event.val < p.1.val := fun p mp => by
    rw [is.1] at mp; simpa using (take_while _ _).2.2 p mp
  have slice : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
  obtain ⟨r,run,e⟩ := Straight.result (core.slice.Slice.partition_point.spec (walk.extend_with_retry.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1PairU64UsizeBool li si di ci ri ai)
    (alloc.vec.Vec.deref v) event cut (by rw [slice]; exact (List.takeWhile_sublist _).length_le) (fun i hi => by
      have at_ : (alloc.vec.Vec.deref v).val[i]'hi = v.val[i]'(by simpa [slice] using hi) := by simp [slice]
      rw [at_]
      have lt : i < v.val.length := by simpa [slice] using hi
      have test : decide (i < cut) = decide (event.val < (v.val[i]).1.val) := by
        by_cases c : i < cut
        · have := big (v.val[i]) (List.mem_take_iff_getElem.mpr ⟨i,by omega,rfl⟩)
          simp [c,this]
        · have := small (v.val[i]) (by rw [← is.2]; exact List.mem_drop_iff_getElem.mpr ⟨i-cut,by omega,by congr 1; omega⟩)
          simp [c]; omega
      rw [test]
      rfl))
  cases same (run.symm.trans h)
  rw [e]
  exact ⟨big,by rw [is.2]; exact small⟩

/-- What the files up to this visit define is taken from the end of the list. -/
theorem defines_ok {v w : alloc.vec.Vec Said} {d : List Said} {event : Std.U64} {first : Std.Usize} {s t : bald_archive_extract.IdState} {u} {f} (down : Down v.val)
    (cut : core.slice.Slice.partition_point (walk.extend_with_retry.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1PairU64UsizeBool li si di ci ri ai) (alloc.vec.Vec.deref v) event = ok first)
    (drain : alloc.vec.Vec.drain alloc.alloc.Global.Insts.CoreAllocAllocatorNightly (core.ops.range.BoundsRangeFrom Std.Usize) v { start := first } = ok (d,w))
    (h : bald_archive_extract.IdState.add_definitions (core.iter.traits.collect.IntoIterator.Blanket (core.iter.traits.iterator.IteratorMap
      (alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator (Std.U64 × Std.Usize) alloc.alloc.Global)
      (walk.extend_with_retry.closure_2.Insts.CoreOpsFunctionFnMutTuplePairU64UsizeUsize li si di ci ri ai))) s { iter := d, f := f } = ok (.Ok u,t)) :
    v.val = w.val ++ d ∧ (∀ p ∈ w.val, event.val < p.1.val) ∧ (∀ p ∈ d, p.1.val ≤ event.val) ∧ Marked s.bits.val t.bits.val (d.map (·.2.val)) := by
  obtain ⟨big,small⟩ := cut_ok down cut
  unfold alloc.vec.Vec.drain at drain
  simp only [core.ops.range.BoundsRangeFrom,core.ops.range.BoundsRangeFrom.start_bound,core.ops.range.BoundsRangeFrom.end_bound,Std.bind_ok] at drain
  split at drain
  · obtain ⟨r,rest,drain⟩ := bind_ok.mp drain
    cases same drain
    have rest : w.val = v.val.take first.val := by simpa using vec_ok rest
    refine ⟨by rw [rest]; simp,by rw [rest]; exact big,by simpa using small,?_⟩
    unfold bald_archive_extract.IdState.add_definitions at h
    obtain ⟨i,into,h⟩ := bind_ok.mp h
    cases same into
    refine definitions_ok (rest := fun m => (m.iter : List Said).map (·.2.val)) ?_ h
    intro it o it' next
    obtain ⟨⟨o1,i⟩,taken,next⟩ := bind_ok.mp next
    cases same taken
    cases e : (it.iter : List Said) with
    | nil => rw [e] at next; cases same next; show (it.iter : List Said).map _ = _; rw [e]; rfl
    | cons x l =>
      rw [e] at next
      obtain ⟨⟨y,f'⟩,call,next⟩ := bind_ok.mp next
      cases same call
      cases same next
      show (it.iter : List Said).map _ = _
      rw [e]; rfl
  · simp at drain

end

end PeScanRust
