import FrameOutput

/-! Joining the plans that the sections of a GNU link made for the header returns: no counter overflows and no index is out of bounds. -/
open Aeneas Aeneas.Std Result bald_eh_frame
open bald_eh_frame.bald_eh_frame_policy (SpanIndex HeaderPlanBuilder)
open core.iter.traits.iterator (Iterator)
namespace FramePlan
variable {σ : Type} [Foreign σ] [Calls σ]
abbrev Span := bald_eh_frame.bald_eh_frame_runs.spans.Span

/-- Collecting the finitely many pairs of an iterator into a map returns. -/
def Collects (σ : Type) [Foreign σ] [Calls σ] : Prop :=
  ∀ {I : Type} (it : Iterator I (Std.Usize × Std.Usize)) (i : I) (xs : List (Std.Usize × Std.Usize)), it.Yields i xs →
    ∃ m, Iterator.collect.default it (std.collections.hash.map.HashMapKVSGlobal.Insts.CoreIterTraitsCollectFromIteratorPair (σ := σ) Std.Usize core.cmp.EqUsize
      Usize.Insts.CoreHashHash rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault) i = ok m

theorem finds (index : SpanIndex) (spans : Slice Span) (home : Std.Usize) : ∃ o i, SpanIndex.find index spans home = ok (o,i) := by
  have search := core.slice.iter.IteratorSliceIter.position_eq SpanIndex.find.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2SpanBool home
    (fun s => decide (s.section = home)) (fun s => rfl) spans
  obtain ⟨last,large⟩ := index
  have near : ∃ b, core.option.Option.is_some_and SpanIndex.find.closure.Insts.CoreOpsFunctionFnOnceTupleShared2SpanBool spans.val[last.val]? home = ok b := by
    cases spans.val[last.val]? <;> exact ⟨_,rfl⟩
  obtain ⟨b,near⟩ := near
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Span) spans last = ok spans.val[last.val]? := by
    simp [core.slice.Slice.get]
  unfold SpanIndex.find
  simp only [get,near,bind_ok]
  cases b with
  | true => exact ⟨_,_,rfl⟩
  | false =>
    cases large with
    | none =>
      simp only [Bool.false_eq_true,ite_false,core.slice.Slice.iter,bind_ok,search]
      split <;> simp only [bind_ok,uncurry_apply_pair] <;> exact ⟨_,_,rfl⟩
    | some m =>
      simp only [Bool.false_eq_true,ite_false,std.collections.hash.map.HashMap.get.spec (core.borrow.Borrow.Blanket Std.Usize) core.cmp.EqUsize m home id
        (fun _ _ => rfl) (fun _ => rfl),bind_ok]
      cases (m.entries.find? fun e => decide (home = id e.1)).map Prod.snd <;>
        simp only [core.option.Option.copied,bind_ok,uncurry_apply_pair] <;> exact ⟨_,_,rfl⟩

theorem inserts (collects : Collects σ) (index : SpanIndex) (spans : Slice Span) (some_ : 0 < spans.val.length) :
    ∃ i, SpanIndex.inserted (σ := σ) index spans = ok i := by
  obtain ⟨n,sub,wrap,is⟩ := Straight.minusSize (Slice.len spans) 1#usize (by simp; omega)
  have is : n.val = spans.val.length-1 := by simpa using is
  have pure_ {α : Type} (x : α) : lift x = ok x := rfl
  have both := And.intro (And.intro sub wrap) @pure_
  obtain ⟨last,large⟩ := index
  unfold SpanIndex.inserted
  simp only [both,bind_ok]
  cases large with
  | none =>
    dsimp only
    split
    · obtain ⟨ys,yields,_⟩ := FrameOutput.numbered spans _ 0#usize rfl
      have yields : (core.iter.traits.iterator.IteratorEnumerate (core.iter.traits.iterator.IteratorSliceIter Span)).Yields ⟨⟨spans,0⟩,0#usize⟩ ys := yields
      have pairs := yields.map SpanIndex.inserted.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared2SpanPairUsizeUsize ()
        (fun x => (x.2.section,x.1)) (fun _ _ => rfl)
      obtain ⟨m,run⟩ := collects _ _ _ pairs
      simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,core.iter.traits.iterator.Iterator.enumerate.default,
        core.iter.traits.iterator.Iterator.map.default,bind_ok,run]
      exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩
  | some m =>
    obtain ⟨s,get,_⟩ := Straight.result (Slice.index_usize_spec spans n (by change n.val < spans.val.length; omega))
    have search : ∀ es : List (Std.Usize × Std.Usize), ∃ o, std.collections.hash.map.search (core.borrow.Borrow.Blanket Std.Usize) core.cmp.EqUsize s.section es = ok o := fun es => by
      have := std.collections.hash.map.HashMap.get.spec (core.borrow.Borrow.Blanket Std.Usize) core.cmp.EqUsize ⟨es⟩ s.section id (fun _ _ => rfl) (fun _ => rfl)
      exact ⟨_,this⟩
    obtain ⟨o,search⟩ := search m.entries
    simp only [get,bind_ok,std.collections.hash.map.HashMap.insert,search,uncurry_apply_pair]
    exact ⟨_,rfl⟩

theorem extends_ (spans : Slice Span) (slot : Std.Usize) (incoming : Span) :
    ∃ o s, bald_eh_frame.bald_eh_frame_runs.spans.extend spans slot incoming = ok (o,s) ∧ s.val.length = spans.val.length := by
  unfold bald_eh_frame.bald_eh_frame_runs.spans.extend
  by_cases out : slot ≥ Slice.len spans
  · exact ⟨_,_,by simp only [out,ite_true]; rfl,rfl⟩
  · have inside : slot.val < spans.val.length := by scalar_tac
    obtain ⟨s,get,_⟩ := Straight.result (Slice.index_usize_spec spans slot inside)
    have put : Slice.index_mut_usize spans slot = ok (s,Slice.set spans slot) := by
      unfold Slice.index_mut_usize; rw [get]; exact bind_ok _ _
    simp only [out,ite_false,get,put,bind_ok]
    split
    · exact ⟨_,_,rfl,rfl⟩
    · exact ⟨_,_,rfl,by simp⟩

theorem merges (collects : Collects σ) (h : HeaderPlanBuilder) (incoming : Span) (room : h.spans.val.length < Std.Usize.max) :
    ∃ h', HeaderPlanBuilder.merge_span (σ := σ) h incoming = ok h' ∧ h'.count = h.count ∧ h'.spans.val.length ≤ h.spans.val.length+1 := by
  obtain ⟨slot,index,find⟩ := finds h.index (alloc.vec.Vec.deref h.spans) incoming.section
  have pushes : ∀ v : alloc.vec.Vec Span, v.val.length = h.spans.val.length → ∃ w i, alloc.vec.Vec.push v incoming = ok w ∧
      SpanIndex.inserted (σ := σ) index (alloc.vec.Vec.deref w) = ok i ∧ w.val.length = h.spans.val.length+1 := fun v len => by
    obtain ⟨w,push,is⟩ := Straight.result (alloc.vec.Vec.push_spec v incoming (by omega))
    obtain ⟨i,insert⟩ := inserts collects index (alloc.vec.Vec.deref w) (by simp [alloc.vec.Vec.deref,is])
    exact ⟨w,i,push,insert,by simp [is,len]⟩
  unfold HeaderPlanBuilder.merge_span
  simp only [find,bind_ok,uncurry_apply_pair]
  cases slot with
  | none =>
    obtain ⟨w,i,push,insert,len⟩ := pushes h.spans rfl
    simp only [bind_ok,uncurry_apply_pair,push,insert]
    exact ⟨_,rfl,rfl,le_of_eq len⟩
  | some slot =>
    obtain ⟨o,s,run,len⟩ := extends_ h.spans.slice slot incoming
    simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,run]
    cases o with
    | some follows => exact ⟨_,rfl,rfl,by change s.val.length ≤ h.spans.val.length+1; have : h.spans.slice.val.length = h.spans.val.length := rfl; omega⟩
    | none =>
      obtain ⟨w,i,push,insert,len⟩ := pushes ⟨s⟩ len
      simp only [push,bind_ok,insert]
      exact ⟨_,rfl,rfl,le_of_eq len⟩

theorem all_merge (collects : Collects σ) : ∀ (xs : List Span) (iter : alloc.vec.into_iter.IntoIter Span) (h : HeaderPlanBuilder), iter.val = xs →
    h.spans.val.length+xs.length ≤ Std.Usize.max →
    ∃ h', HeaderPlanBuilder.append_loop (σ := σ) iter h = ok h' ∧ h'.count = h.count ∧ h'.spans.val.length ≤ h.spans.val.length+xs.length := by
  intro xs
  induction xs with
  | nil =>
    intro iter h here _
    exact ⟨h,LoopRounds.last (by simp only [HeaderPlanBuilder.append_loop.body,FrameGather.next_none iter here,bind_ok,uncurry_apply_pair]),rfl,by simp⟩
  | cons x xs ih =>
    intro iter h here room
    simp only [List.length_cons] at room
    obtain ⟨h1,merge,count,len⟩ := merges collects h x (by omega)
    obtain ⟨iter',step,here'⟩ := FrameGather.next_some iter x xs here
    obtain ⟨h',run,count',len'⟩ := ih iter' h1 here' (by omega)
    exact ⟨h',(LoopRounds.more (by simp only [HeaderPlanBuilder.append_loop.body,step,bind_ok,uncurry_apply_pair,merge])).trans run,count'.trans count,by simp; omega⟩

/-- `h` counts at most `n` FDEs, and each of its runs holds one. -/
def Small (n : Nat) (h : HeaderPlanBuilder) : Prop := h.count.val ≤ n ∧ h.spans.val.length ≤ n

theorem Small.mono {m n : Nat} {h : HeaderPlanBuilder} (small : Small m h) (le : m ≤ n) : Small n h := ⟨small.1.trans le,small.2.trans le⟩

/-- **The plans of two parts of a link join.** -/
theorem appends (collects : Collects σ) {a b : HeaderPlanBuilder} {m n : Nat} (left : Small m a) (right : Small n b) (room : m+n ≤ Std.Usize.max) :
    ∃ h, HeaderPlanBuilder.append (σ := σ) a b = ok h ∧ Small (m+n) h := by
  obtain ⟨count,add,wrap,is⟩ := Straight.plusSize a.count b.count (by have := left.1; have := right.1; omega)
  obtain ⟨h,run,same,len⟩ := all_merge collects b.spans.val b.spans
    {a with count := count, unordered := a.unordered || b.unordered, exact := a.exact || b.exact, omitted := a.omitted || b.omitted} rfl
    (by have := left.2; have := right.2; simp only; omega)
  refine ⟨h,?_,by rw [same]; have := left.1; have := right.1; simp only; omega,by have := left.2; have := right.2; simp only at len; omega⟩
  unfold HeaderPlanBuilder.append
  have pure_ {α : Type} (x : α) : lift x = ok x := rfl
  have both := And.intro (And.intro add wrap) @pure_
  simp only [both,bind_ok,alloc.vec.IntoIteratorVec.into_iter]
  exact (bind_ok _ _).trans run

/-- What is asked of the plans once the sections are read, which Aeneas does not translate: that of a section ends with no more FDEs than it
was shown, and that of the link starts empty. -/
structure Ends (Held : Nat → bald_eh_frame_plan.Tracker (σ := σ) → Prop) : Prop where
  finish : ∀ n t, n < 4294967295 → Held n t → ∃ b, bald_eh_frame_plan.Tracker.finish t = ok b ∧ Small n b
  starts : ∃ h, core.bool.Bool.then (P.Insts.CoreOpsFunctionFnOnceTupleBox (σ := σ) HeaderPlanBuilder.Insts.CoreDefaultDefault) true
    (Box.Insts.CoreDefaultDefault.default HeaderPlanBuilder.Insts.CoreDefaultDefault) = ok (some h) ∧ Small 0 h
  collects : Collects σ

/-- The section's plan was shown no more FDEs than the section has records. -/
def Told (Held : Nat → bald_eh_frame_plan.Tracker (σ := σ) → Prop) (y : FrameOutput.Parsed σ) : Prop :=
  ∀ t, y.2.2.2 = some t → ∃ n, n ≤ y.1.val.length ∧ Held n t

theorem joins {Held : Nat → bald_eh_frame_plan.Tracker (σ := σ) → Prop} (ends : Ends Held) : ∀ (ys : List (FrameOutput.Parsed σ)) (h : HeaderPlanBuilder) (m : Nat),
    Small m h → (∀ y ∈ ys, Told Held y) → m+(ys.map (·.1.val.length)).sum < 4294967295 → ∃ last, FrameOutput.Joins (some h) ys last
  | [], h, _, _, _, _ => ⟨_,.nil⟩
  | y :: ys, h, m, small, told, room => by
    simp only [List.map_cons,List.sum_cons] at room
    have rest := fun z mem => told z (List.mem_cons_of_mem _ mem)
    obtain ⟨rs,ks,f,proof⟩ := y
    cases proof with
    | none =>
      obtain ⟨last,more⟩ := joins ends ys h m small rest (by omega)
      exact ⟨last,.cons rfl more⟩
    | some t =>
      obtain ⟨n,le,held⟩ := told _ List.mem_cons_self t rfl
      dsimp only at le room
      obtain ⟨b,run,part⟩ := ends.finish n t (by omega) held
      obtain ⟨h',add,all⟩ := appends ends.collects small part (by scalar_tac)
      obtain ⟨last,more⟩ := joins ends ys h' (m+n) all rest (by omega)
      exact ⟨last,.cons (by simp only [FrameOutput.join,run,bind_ok,add]) more⟩

/-- **The plans of the sections of a link make one for its header.** LLD's table has a row for each FDE, and a link without a table has none:
neither plans it while it parses, so nothing is asked then. -/
theorem planned {Held : Nat → bald_eh_frame_plan.Tracker (σ := σ) → Prop} {track : Bool} (ends : track = true → Ends Held) (ys : List (FrameOutput.Parsed σ))
    (told : ∀ y ∈ ys, Told Held y) (few : (ys.map (·.1.val.length)).sum < 4294967295) :
    ∃ header last, core.bool.Bool.then (P.Insts.CoreOpsFunctionFnOnceTupleBox (σ := σ) HeaderPlanBuilder.Insts.CoreDefaultDefault) track
      (Box.Insts.CoreDefaultDefault.default HeaderPlanBuilder.Insts.CoreDefaultDefault) = ok header ∧ FrameOutput.Joins header ys last := by
  cases track with
  | false => exact ⟨none,none,rfl,FrameOutput.unplanned ys⟩
  | true =>
    obtain ⟨h,run,empty⟩ := (ends rfl).starts
    obtain ⟨last,all⟩ := joins (ends rfl) ys h 0 empty told (by omega)
    exact ⟨some h,last,run,all⟩

#print axioms appends
#print axioms planned
end FramePlan
