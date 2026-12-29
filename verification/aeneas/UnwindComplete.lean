import UnwindAdded

/-! `complete_entries`: every address keeps the rules of the entry that its function brought, and nothing else gets any. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_unwind_write
open UnwindMerge (Item Boundary key Ordered whole stable earliest)
open UnwindFinish (step_eq Run governs leads Blank Repeats compact_run)
open UnwindSort (Sorted)
open UnwindMerging (merge_run whole_nil)
open UnwindAdded
namespace UnwindComplete

set_option linter.unusedSimpArgs false

/-- The entry that counts at an offset: the first that starts a function there, else the first. -/
def lead (es : List Item) (a : Nat) : Option Item := (es.find? (key · = 2*a)).or (es.find? (key · = 2*a+1))

theorem lead_at {es : List Item} {a : Nat} {e : Item} (h : lead es a = some e) : e ∈ es ∧ e.func_off.val = a := by
  have of : ∀ {k}, es.find? (key · = k) = some e → e ∈ es ∧ key e = k := fun h =>
    ⟨List.mem_of_find?_eq_some h,by simpa using List.find?_some h⟩
  rcases Option.or_eq_some_iff.mp h with h | ⟨_,h⟩ <;> obtain ⟨mem,is⟩ := of h <;> refine ⟨mem,?_⟩ <;>
    unfold key at is <;> have := Bool.toNat_le (Boundary e) <;> omega

theorem lead_some {es : List Item} {a : Nat} (h : ∃ e ∈ es, e.func_off.val = a) : (lead es a).isSome = true := by
  obtain ⟨e,mem,is⟩ := h
  unfold lead
  rw [Option.isSome_or]
  have : key e = 2*a ∨ key e = 2*a+1 := by unfold key; rw [is]; cases Boundary e <;> simp
  rcases this with k | k
  · rw [Bool.or_eq_true]; exact .inl (List.find?_isSome.mpr ⟨e,mem,by simpa using k⟩)
  · rw [Bool.or_eq_true]; exact .inr (List.find?_isSome.mpr ⟨e,mem,by simpa using k⟩)

/-- What the entries `es`, in any order, become. -/
structure Complete (es : List Item) (limit : Nat) (out : List Item) : Prop where
  rising : out.Pairwise fun a b => a.func_off.val < b.func_off.val
  within : ∀ e ∈ out, e ∈ es ∧ e.func_off.val ≤ limit
  /-- Up to the next entry, the one that counts at `a` governs. If it has no rules, another without any can. -/
  serves : ∀ a n, a+n ≤ limit → (∃ e ∈ es, e.func_off.val = a) → (∀ e ∈ es, e.func_off.val ≤ a ∨ a+n ≤ e.func_off.val) →
    ∀ at_, a ≤ at_ → at_ < a+n → ∃ e, governs out at_ = some e ∧
      (lead es a = some e ∨ Boundary e = true ∧ e.func_off.val ≤ a ∧ ∀ f ∈ lead es a, Boundary f = true)

theorem last_mem {limit : Nat} {es ks : List Item} {last : Option Item} (h : Run limit es last ks) : ∀ l ∈ last, l ∈ es := by
  induction h with
  | nil => simp
  | skip _ _ ih => exact fun l hl => List.mem_append_left _ (ih l hl)
  | keep _ _ _ _ => rintro l ⟨⟩; simp
  | drop _ _ _ _ _ => rintro l ⟨⟩; simp

/-- Compaction leaves an entry at or before each that lies below the end. -/
theorem some_kept {limit : Nat} {es ks : List Item} {last : Option Item} (h : Run limit es last ks) (sorted : Ordered es) :
    ∀ e ∈ es, e.func_off.val < limit → ∃ k ∈ ks, k.func_off.val ≤ e.func_off.val := by
  induction h with
  | nil => simp
  | @skip es last ks e run again ih =>
    have parts := List.pairwise_append.mp sorted
    intro f mem low
    rcases List.mem_append.mp mem with mem | mem
    · exact ih parts.1 f mem low
    · rw [List.mem_singleton.mp mem] at low ⊢
      cases last with
      | none => simp [Repeats] at again
      | some l =>
        have before := last_mem run l rfl
        have := (List.pairwise_append.mp (UnwindFinish.Ordered.address sorted)).2.2 l before e (by simp)
        obtain ⟨k,mem,le⟩ := ih parts.1 l before (by omega)
        exact ⟨k,mem,by omega⟩
  | @keep es last ks e run new pass ih =>
    intro f mem low
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨k,mem,le⟩ := ih (List.pairwise_append.mp sorted).1 f mem low
      exact ⟨k,by simp [mem],le⟩
    · exact ⟨e,by simp,by rw [List.mem_singleton.mp mem]⟩
  | @drop es last ks e run new above bound ih =>
    intro f mem low
    rcases List.mem_append.mp mem with mem | mem
    · exact ih (List.pairwise_append.mp sorted).1 f mem low
    · rw [List.mem_singleton.mp mem] at low; exact absurd low above

/-- `finish` on a sorted list with the entries of `es`. -/
theorem finish_run {es : List Item} (m : alloc.vec.Vec Item) (limit : Std.U32) (sorted : Ordered m.val) (from_ : ∀ e ∈ m.val, e ∈ es)
    (same : ∀ k, m.val.find? (key · = k) = es.find? (key · = k)) (functions : ∀ e ∈ es, Boundary e = false → e.func_off.val ≤ limit.val) :
    ∃ out, finish m limit = ok (out,limit) ∧ Complete es limit.val out.val := by
  obtain ⟨n,s,last,run,small,is⟩ := compact_run m.slice limit
  have deref : m.slice.val = m.val := rfl
  rw [deref] at is
  have view : (⟨s⟩ : alloc.vec.Vec Item).val = s.val := rfl
  refine ⟨.from (s.val.take n.val) (by simp),?_,?_⟩
  · unfold finish
    simp only [alloc.vec.Vec.deref_mut,lift,step_eq,bind_ok,uncurry]
    refine (Straight.pass run _).trans ?_
    simp only [uncurry]
    exact Straight.pass (show alloc.vec.Vec.truncate ⟨s⟩ n = ok (.from (s.val.take n.val) _) from rfl) _
  rw [alloc.vec.Vec.from_val]
  have rising := (is.increasing sorted).1
  have kept : ∀ {es ks : List Item} {last : Option Item}, Run limit.val es last ks → ∀ e ∈ ks,
      e.func_off.val < limit.val ∨ Boundary e = false := by
    intro es ks last h
    induction h with
    | nil => simp
    | skip _ _ ih => exact ih
    | keep _ _ pass ih =>
      intro e mem
      rcases List.mem_append.mp mem with mem | mem
      · exact ih e mem
      · rw [List.mem_singleton.mp mem]; exact pass
    | drop _ _ _ _ ih => exact ih
  have mem : ∀ e ∈ s.val.take n.val, e ∈ m.val := fun e h => is.sublist.subset h
  refine ⟨rising,fun e h => ⟨from_ e (mem e h),?_⟩,fun a n' top here apart at_ low high => ?_⟩
  · rcases kept is e h with low | function
    · exact Nat.le_of_lt low
    · exact functions e (from_ e (mem e h)) function
  -- The entry that counts is the first at its address in the sorted list.
  have heads : ∀ k, (m.val.filter fun e => key e = k).head? = es.find? (key · = k) := fun k => by rw [List.head?_filter,same]
  have first : m.val.find? (·.func_off.val = a) = lead es a := by rw [earliest m.val sorted a,heads,heads]; rfl
  obtain ⟨e,counts⟩ := Option.isSome_iff_exists.mp (lead_some here)
  rw [counts] at first
  have inside := List.mem_of_find?_eq_some first
  have start : e.func_off.val = a := by simpa using List.find?_some first
  have closest : ∃ g, governs m.val at_ = some g ∧ g.func_off.val = a := by
    have ne : (m.val.filter fun e => e.func_off.val ≤ at_) ≠ [] := List.ne_nil_of_mem (List.mem_filter.mpr ⟨inside,by simp; omega⟩)
    refine ⟨_,List.getLast?_eq_some_getLast ne,?_⟩
    have last := List.mem_filter.mp (List.getLast_mem ne)
    have low' : (m.val.filter fun e => e.func_off.val ≤ at_).getLast ne |>.func_off.val |> (· ≤ at_) := by simpa using last.2
    have := apart _ (from_ _ last.1)
    have order : a ≤ ((m.val.filter fun e => e.func_off.val ≤ at_).getLast ne).func_off.val := by
      have pair := (UnwindFinish.Ordered.address sorted).filter fun e => decide (e.func_off.val ≤ at_)
      obtain ⟨i,hi,isi⟩ := List.mem_iff_getElem.mp (List.mem_filter (p := fun e : Item => decide (e.func_off.val ≤ at_)).mpr ⟨inside,by simp; omega⟩)
      rw [List.getLast_eq_getElem,← start,← isi]
      rcases Nat.lt_or_eq_of_le (show i ≤ (m.val.filter fun e => e.func_off.val ≤ at_).length-1 by omega) with lt | eq
      · exact List.pairwise_iff_getElem.mp pair i _ hi (by omega) lt
      · simp only [eq]; exact Nat.le_refl _
    omega
  obtain ⟨g,gov,isg⟩ := closest
  have leads_ : leads m.val at_ = some e := by rw [leads,gov,Option.bind_some,isg]; exact first
  rcases is.serves sorted at_ (by omega) with eq | ⟨blank,blank'⟩
  · exact ⟨e,by rw [eq,leads_],.inl counts⟩
  · obtain ⟨k,hk,le⟩ := some_kept is sorted e inside (by omega)
    have ne : ((s.val.take n.val).filter fun e => e.func_off.val ≤ at_) ≠ [] := List.ne_nil_of_mem (List.mem_filter.mpr ⟨hk,by simp; omega⟩)
    have some_ : governs (s.val.take n.val) at_ = some (((s.val.take n.val).filter fun e => e.func_off.val ≤ at_).getLast ne) :=
      List.getLast?_eq_some_getLast ne
    refine ⟨_,some_,.inr ⟨blank _ some_,?_,fun f hf => ?_⟩⟩
    · have last := List.mem_filter.mp (List.getLast_mem ne)
      have := apart _ (from_ _ (mem _ last.1))
      have : _ ≤ at_ := of_decide_eq_true last.2
      omega
    · rw [counts] at hf; cases hf; exact blank' _ leads_

/-- Whether the first entry that counts at an offset has rules. -/
theorem covers_of {es l : List Item} (sorted : Sorted es l) (a : Nat) : covers l a = (lead es a).any (!Boundary ·) := by
  unfold covers
  rw [earliest l sorted.ordered a,List.head?_filter,List.head?_filter,sorted.leads,sorted.leads]; rfl

theorem closure_tells (l : alloc.vec.Vec Item) (sorted : Ordered l.val) :
    Tells complete_entries.closure.Insts.CoreOpsFunctionFnMutTupleU32Bool (covers l.val)
      fun s k => s.1 = l ∧ s.2.val ≤ l.val.length ∧ Passed l.val s.2 k := ⟨by
  rintro ⟨v,next⟩ k a ⟨rfl,le,passed⟩ order
  have deref : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]
  obtain ⟨next',run,le',passed'⟩ := has_entry_run v.deref (by rw [deref]; exact sorted) a _ next rfl (by rw [deref]; exact le)
    (by rw [deref]; exact fun e mem => Nat.lt_of_lt_of_le (passed e mem) order)
  rw [deref] at le' passed'
  refine ⟨(v,next'),?_,rfl,le',passed'⟩
  change core.ops.function.FnMut.dropBack _ _ _ = _
  simp only [core.ops.function.FnMut.dropBack,complete_entries.closure.Insts.CoreOpsFunctionFnMutTupleU32Bool.call_mut,run,step_eq,bind_ok,uncurry,deref]
  exact Straight.pass (x := (_,_,_)) rfl _⟩

theorem adds_length {inputs : UnwindInfoInputs} {covered : Nat → Bool} {fs : List bald_macho_unwind.Fde} {es : List Item} (h : Adds inputs covered fs es) :
    es.length ≤ 2*fs.length := by
  induction h with
  | nil => simp
  | skip _ _ ih => simp only [List.length_cons]; omega
  | lead _ _ leads _ ih =>
    obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := leads
    simp only [List.length_cons,List.length_append,List.length_nil]; omega

/-- What the merge leaves of a key: the entry of the first list, else that of the second. -/
theorem found_whole {raw new l m : List Item} (hl : Sorted raw l) (hm : Sorted new m) (k : Nat) :
    (whole l m).find? (key · = k) = (raw ++ new).find? (key · = k) := by
  rw [← List.head?_filter,stable l m hl.ordered hm.ordered k,List.head?_filter,List.find?_append,List.find?_append,hl.leads,hm.leads]

/-- **`complete_entries`** for the entries `raw` of all objects. `new` are those of functions that have only a record in `__eh_frame`. -/
theorem complete_run (par : bald_par.Par) (inputs : UnwindInfoInputs) (raw : alloc.vec.Vec Item) (limit : Std.U32) (whole_ : Whole inputs.out_secs.val)
    (order : inputs.fde_offsets.val.Pairwise fun f g => f.address.val ≤ g.address.val) (short : Short inputs inputs.fde_offsets.val)
    (room : raw.val.length+2*inputs.fde_offsets.val.length ≤ Std.Usize.max) (functions : ∀ e ∈ raw.val, Boundary e = false → e.func_off.val ≤ limit.val) :
    ∃ out limit' new, complete_entries par inputs raw limit = ok (out,limit') ∧
      Adds inputs (fun a => (lead raw.val a).any (!Boundary ·)) inputs.fde_offsets.val new ∧ limit'.val = ends new limit.val ∧
      Complete (raw.val ++ new) limit'.val out.val := by
  obtain ⟨l,sort,sorted⟩ := UnwindSort.sorted_run par raw
  have same : covers l.val = fun a => (lead raw.val a).any (!Boundary ·) := funext (covers_of sorted)
  -- A second list keeps functions below the end.
  have below : ∀ {new : List Item} {n : Nat}, (∀ e ∈ new, Boundary e = false → ∃ stop ∈ new, e.func_off.val ≤ stop.func_off.val) → n = ends new limit.val →
      ∀ e ∈ raw.val ++ new, Boundary e = false → e.func_off.val ≤ n := by
    rintro new _ bounded rfl e mem function
    have grows : ∀ (es : List Item) (n : Nat), n ≤ ends es n ∧ ∀ e ∈ es, e.func_off.val ≤ ends es n := by
      intro es
      induction es with
      | nil => intro n; exact ⟨Nat.le_refl _,by simp⟩
      | cons a es ih =>
        intro n
        have ⟨x,y⟩ := ih (max n a.func_off.val)
        refine ⟨Nat.le_trans (Nat.le_max_left _ _) x,fun e mem => ?_⟩
        rcases List.mem_cons.mp mem with rfl | mem
        · exact Nat.le_trans (Nat.le_max_right _ _) x
        · exact y e mem
    rcases List.mem_append.mp mem with mem | mem
    · exact Nat.le_trans (functions e mem function) (grows new _).1
    · exact (grows new _).2 e mem
  by_cases none : inputs.fde_offsets.val = []
  · obtain ⟨out,run,is⟩ := finish_run (es := raw.val ++ []) l limit sorted.ordered (by simpa using sorted.from_) (by simpa using sorted.leads)
      (by simpa using functions)
    refine ⟨out,limit,[],?_,by rw [none]; exact .nil,rfl,is⟩
    unfold complete_entries
    refine (Straight.pass sort _).trans ?_
    have empty : core.slice.Slice.is_empty inputs.fde_offsets = ok true := by simp [core.slice.Slice.is_empty,none]
    refine (Straight.pass empty _).trans ?_
    simp only [ite_true]
    exact (Straight.pass (x := (l,limit)) rfl _).trans run
  · obtain ⟨added,limit',s',new,run,isa,adds,most⟩ := added_run (closure_tells l sorted.ordered) inputs whole_ order short (alloc.vec.Vec.new Item) limit (l,0#usize)
      ⟨rfl,Nat.zero_le _,by simp [Passed]⟩ (by simp [alloc.vec.Vec.new]; omega)
    have isa : added.val = new := by simpa [alloc.vec.Vec.new] using isa
    subst isa
    rw [same] at adds
    have few : added.val.length ≤ 2*inputs.fde_offsets.val.length := adds_length adds
    have paired : ∀ e ∈ added.val, Boundary e = false → ∃ stop ∈ added.val, e.func_off.val ≤ stop.func_off.val := fun e mem _ => ⟨e,mem,Nat.le_refl _⟩
    obtain ⟨m,merged,sorted',run',ism⟩ := merge_run par l added sorted.ordered (by have := sorted.few; omega)
    have ordered : Ordered merged.val := by rw [ism]; exact UnwindMerge.ordered _ _ sorted.ordered sorted'.ordered
    obtain ⟨out,done_,is⟩ := finish_run (es := raw.val ++ added.val) merged limit' ordered (fun e mem => by
        rw [ism] at mem
        rcases List.mem_append.mp ((UnwindMerge.complete _ _).mem_iff.mp mem) with mem | mem
        · exact List.mem_append_left _ (sorted.from_ e mem)
        · exact List.mem_append_right _ (sorted'.from_ e mem))
      (fun k => by rw [ism]; exact found_whole sorted sorted' k) (below paired most)
    refine ⟨out,limit',added.val,?_,adds,most,is⟩
    obtain ⟨b,empty,chosen⟩ : ∃ b, alloc.vec.Vec.is_empty added = ok b ∧ (if b then ok l else merge par l added) = ok merged := by
      by_cases nothing : added.val = []
      · have empty : alloc.vec.Vec.is_empty added = ok true := by simp [alloc.vec.Vec.is_empty,nothing]
        refine ⟨true,empty,?_⟩
        have : merge par l added = ok l := by unfold merge; refine (Straight.pass empty _).trans ?_; rfl
        rw [← run',this]; rfl
      · exact ⟨false,by simp [alloc.vec.Vec.is_empty,nothing],run'⟩
    unfold complete_entries
    refine (Straight.pass sort _).trans ?_
    have some_ : core.slice.Slice.is_empty inputs.fde_offsets = ok false := by simp [core.slice.Slice.is_empty,none]
    refine (Straight.pass some_ _).trans ?_
    simp only [Bool.false_eq_true,ite_false]
    refine (Straight.pass (x := (merged,limit')) ?_ _).trans done_
    refine (Straight.pass run _).trans ?_
    simp only [uncurry]
    refine (Straight.pass empty _).trans ?_
    exact (Straight.pass chosen _).trans rfl

#print axioms complete_run
#print axioms finish_run
end UnwindComplete
