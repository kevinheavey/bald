import MachoChainedPlan

/-! Each segment gets the chains of the fixups in it, and every fixup is in one. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_chained
open PartialLoop (bound got got_mut pushed)
open MachoLink.Tables (Write Holds apart apart_tail putAll putAll_holds putAll_other)
open MachoLink.Tables.Chain (Slot Format pageStarts paged)
open MachoStore (whole)
open MachoChainedPages (Ready pointers place)
open MachoChainedPlan (at_index)
namespace MachoChainedSpread
set_option linter.unusedSimpArgs false
-- Each overflow mode has its own spelling of a sum.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

local notation "Fixup" => SharedTypes.bald_macho_chain_encoding.Fixup
local notation "Record" => SharedTypes.bald_macho_chain_encoding.ImportRecordId
local notation "Span" => SharedTypes.bald_macho_chain_encoding.SegmentSpan

private theorem same {α : Type} {a b : α} (h : ok a = ok b) : a = b := by simpa using h

/-! ## The order of the segments -/

abbrev Pair := Std.U64 × Std.Usize

def below (a b : Pair) : Bool := decide (a.1.val < b.1.val ∨ a.1.val = b.1.val ∧ a.2.val < b.2.val)

theorem sorted (s : Slice Pair) : ∃ out, core.slice.Slice.sort_unstable (Pair.Insts.CoreCmpOrd core.cmp.OrdU64 core.cmp.OrdUsize) s = ok out ∧ out.val.Perm s.val := by
  have lt (a b : Pair) : (Pair.Insts.CoreCmpOrd core.cmp.OrdU64 core.cmp.OrdUsize).partialOrdInst.lt a b = ok (below a b) := by
    have p1 (x y : Std.U64) : core.cmp.impls.PartialOrdU64.partial_cmp x y = some (compare x.val y.val) := rfl
    have p2 (x y : Std.Usize) : core.cmp.impls.PartialOrdUsize.partial_cmp x y = some (compare x.val y.val) := rfl
    obtain ⟨a,s⟩ := a
    obtain ⟨b,t⟩ := b
    simp only [Pair.Insts.CoreCmpOrd,Pair.Insts.CoreCmpPartialOrdPair,core.cmp.PartialOrd.lt_body,core.tuple.PartialOrdPair.partial_cmp,below,liftFun2,lift,p1,p2,bind_ok,bind_tc_ok]
    rcases Nat.lt_trichotomy a.val b.val with h | h | h
    · simp [Nat.compare_eq_lt.mpr h,h]
    · rcases Nat.lt_trichotomy s.val t.val with k | k | k
      · simp [Nat.compare_eq_eq.mpr h,Nat.compare_eq_lt.mpr k,h,k]
      · simp [Nat.compare_eq_eq.mpr h,Nat.compare_eq_eq.mpr k,h,k]
      · simp [Nat.compare_eq_eq.mpr h,Nat.compare_eq_gt.mpr k,h,show ¬ s.val < t.val by omega]
    · simp [Nat.compare_eq_gt.mpr h,show ¬ a.val < b.val by omega,show ¬ a.val = b.val by omega]
  obtain ⟨out,run,perm,_⟩ := Straight.result (core.slice.Slice.sort_unstable.spec _ s below ⟨lt,by
      intro a b h; simp only [below,decide_eq_true_eq,decide_eq_false_iff_not] at *; omega,by
      intro a b c h g; simp only [below,decide_eq_false_iff_not] at *; omega⟩)
  exact ⟨out,run,perm⟩

private theorem collected {α I : Type} {it : core.iter.traits.iterator.Iterator I α} {i : I} {xs : List α} (yields : it.Yields i xs) {v}
    (h : core.iter.traits.iterator.Iterator.collect.default it (core.iter.traits.collect.FromIteratorVec α) i = ok v) : v.val = xs := by
  by_cases few : xs.length ≤ Std.Usize.max
  · obtain ⟨w,run,is⟩ := yields.collect few
    rw [same (h.symm.trans run)]; exact is
  · simp only [core.iter.traits.iterator.Iterator.collect.default,alloc.vec.FromIteratorVec.from_iter,
      core.iter.traits.collect.IntoIterator.Blanket.into_iter,Std.bind_ok] at h
    rw [yields.contents] at h
    simp [few] at h

private theorem mapped {I T F U : Type} {it : core.iter.traits.iterator.Iterator I T} {i : I} {xs : List T} (h : it.Yields i xs) (fn : core.ops.function.FnMut F T U)
    (f : F) (g : T → U) (call : ∀ x ∈ xs, fn.call_mut f x = ok (g x,f)) :
    (core.iter.traits.iterator.IteratorMap it fn).Yields ⟨i,f⟩ (xs.map g) := by
  induction h with
  | @nil s t stop => exact .nil (t := ⟨t,f⟩) (by simp [core.iter.adapters.map.Map.next,stop])
  | @cons s t x xs step _ ih =>
    refine .cons (t := ⟨t,f⟩) ?_ (ih fun y hy => call y (List.mem_cons_of_mem _ hy))
    simp [core.iter.adapters.map.Map.next,step,call x (List.mem_cons_self ..)]

/-- **Every segment has its turn**, and none ends beyond the address space. -/
theorem segment_order_is {segs : Slice Span} {fixups : Slice Fixup} {order : alloc.vec.Vec Pair} (run : plan.segment_order segs fixups = ok (.Ok order)) :
    (order.val.map (·.2.val)).Perm (List.range segs.val.length) ∧ ∀ s ∈ segs.val, s.offset.val+s.size.val < 2^64 := by
  unfold plan.segment_order at run
  obtain ⟨i,at_,run⟩ := bound run
  obtain rfl : ⟨segs,0⟩ = i := same at_
  obtain ⟨o,sums,run⟩ := bound run
  have fine : (o = none → ∀ s ∈ segs.val, s.offset.val+s.size.val < 2^64) ∧ ∀ r, o = some r → ∃ e, r = .Err e := by
    unfold plan.segment_order_loop0 at sums
    refine PartialPicks.sweeps (it := core.iter.traits.iterator.IteratorSliceIter _) (xs := segs.val) (pack := fun i (_ : Unit) => i)
      (fun rest _ => ∃ pre, segs.val = pre++rest ∧ ∀ s ∈ pre, s.offset.val+s.size.val < 2^64)
      (fun b => (b = none → ∀ s ∈ segs.val, s.offset.val+s.size.val < 2^64) ∧ ∀ r, b = some r → ∃ e, r = .Err e) ?_ ?_
      (core.iter.traits.iterator.Iterator.Yields.ofSlice segs 0) (s := ()) ⟨[],rfl,by simp⟩ sums
    · rintro i j s rest _ r next ⟨pre,parts,each⟩ h
      unfold plan.segment_order_loop0.body at h
      rw [show core.slice.iter.IteratorSliceIter.next i = _ from next] at h
      simp only [bind_ok,uncurry_apply_pair,lift] at h
      split at h
      · cases same h; exact .inr ⟨_,rfl,nofun,fun r e => by cases e; exact ⟨_,rfl⟩⟩
      · rename_i sum
        cases same h
        refine .inl ⟨(),rfl,pre++[s],by rw [parts]; simp,fun x m => ?_⟩
        rcases List.mem_append.mp m with m | m
        · exact each x m
        · obtain rfl := List.mem_singleton.mp m
          have := core.num.checked_add_UScalar_bv_spec x.offset x.size
          cases c : core.num.checked_add_UScalar x.offset x.size with
          | none => exact absurd (by rw [show U64.checked_add x.offset x.size = none from c]; rfl) sum
          | some v => rw [c] at this; have := this.1; scalar_tac
    · rintro i j _ r next ⟨pre,parts,each⟩ h
      unfold plan.segment_order_loop0.body at h
      rw [show core.slice.iter.IteratorSliceIter.next i = _ from next] at h
      simp only [bind_ok,uncurry_apply_pair] at h
      exact ⟨_,(same h).symm,fun _ => by rw [parts]; simpa using each,nofun⟩
  cases o with
  | some r =>
    obtain ⟨e,rfl⟩ := fine.2 r rfl
    cases same run
  | none =>
    refine ⟨?_,fine.1 rfl⟩
    obtain ⟨i,at_,run⟩ := bound run
    obtain rfl : ⟨segs,0⟩ = i := same at_
    obtain ⟨i,at_,run⟩ := bound run
    obtain rfl : ⟨⟨segs,0⟩,0#usize⟩ = i := same at_
    obtain ⟨i,at_,run⟩ := bound run
    obtain rfl : ⟨⟨⟨segs,0⟩,0#usize⟩,()⟩ = i := same at_
    obtain ⟨listed,gather,run⟩ := bound run
    obtain ⟨xs,yields,_,places⟩ := PartialPicks.numbered segs 0#usize _ rfl
    have gather := collected (mapped yields _ () (fun p : Std.Usize × Span => (p.2.offset,p.1)) (fun p _ => rfl)) gather
    obtain ⟨out,sort,perm⟩ := sorted listed.slice
    simp only [alloc.vec.Vec.deref_mut,lift,bind_ok,uncurry_apply_pair] at run
    rw [sort,bind_ok] at run
    obtain ⟨i,at_,run⟩ := bound run
    obtain ⟨o,sweep,run⟩ := bound run
    have only_ : ∀ r, o = some r → ∃ e, r = .Err e := by
      have view : alloc.vec.Vec.deref ⟨out⟩ = out := Slice.ext _ _ (Slice.from_val _ _)
      cases same (show ok (⟨alloc.vec.Vec.deref ⟨out⟩,0⟩ : core.slice.iter.Iter Pair) = ok i from at_)
      rw [view] at sweep
      unfold plan.segment_order_loop1 at sweep
      refine PartialPicks.sweeps (it := core.iter.traits.iterator.IteratorSliceIter _) (xs := out.val) (pack := fun i (s : Std.U64) => (i,s))
        (fun _ _ => True) (fun b => ∀ r, b = some r → ∃ e, r = .Err e) ?_ ?_ (core.iter.traits.iterator.Iterator.Yields.ofSlice out 0) (s := 0#u64) trivial sweep
      · rintro i j ⟨_,k⟩ rest s r next _ h
        have h : plan.segment_order_loop1.body segs fixups i s = ok r := h
        unfold plan.segment_order_loop1.body at h
        rw [show core.slice.iter.IteratorSliceIter.next i = _ from next] at h
        simp only [bind_ok,uncurry_apply_pair,lift] at h
        obtain ⟨x,_,h⟩ := bound h
        split at h
        · cases same h; exact .inl ⟨_,rfl,trivial⟩
        try obtain ⟨_,_,h⟩ := bound h
        split at h
        · obtain ⟨f,_,h⟩ := bound h
          split at h
          · obtain ⟨g,_,h⟩ := bound h
            split at h
            · cases same h; exact .inr ⟨_,rfl,fun r e => by cases e; exact ⟨_,rfl⟩⟩
            · cases same h; exact .inl ⟨_,rfl,trivial⟩
          · cases same h; exact .inl ⟨_,rfl,trivial⟩
        · cases same h; exact .inl ⟨_,rfl,trivial⟩
      · rintro i j s r next _ h
        have h : plan.segment_order_loop1.body segs fixups i s = ok r := h
        unfold plan.segment_order_loop1.body at h
        rw [show core.slice.iter.IteratorSliceIter.next i = _ from next] at h
        simp only [bind_ok,uncurry_apply_pair] at h
        exact ⟨_,(same h).symm,nofun⟩
    cases o with
    | some r => obtain ⟨e,rfl⟩ := only_ r rfl; cases same run
    | none =>
      cases same run
      have := (perm.map (·.2.val))
      refine this.trans (List.Perm.of_eq ?_)
      rw [show listed.slice.val = _ from gather,List.map_map]
      refine Eq.trans ?_ (places.trans ?_)
      · rfl
      · rw [List.range_eq_range']; rfl
#print axioms segment_order_is

/-! ## The fixups in a segment -/

/-- A segment has the place that a fixup is for. -/
def Within (s : Span) (f : Fixup) : Prop := s.offset.val ≤ f.offset.val ∧ f.offset.val < s.offset.val+s.size.val

/-- The search of the first fixup behind a segment finds it. -/
theorem end_found {fixups : Slice Fixup} (order : fixups.val.Pairwise fun f g => f.offset.val ≤ g.offset.val) (limit : Std.U64) :
    ∃ i, core.slice.Slice.partition_point plan.fixups_end.closure.Insts.CoreOpsFunctionFnMutTupleShared3FixupBool fixups limit = ok i ∧
      i.val ≤ fixups.val.length ∧ ∀ k f, k < i.val → fixups.val[k]? = some f → f.offset.val < limit.val := by
  let behind := fun f : Fixup => decide (limit.val ≤ f.offset.val)
  have within : fixups.val.findIdx behind ≤ fixups.val.length := List.findIdx_le_length
  obtain ⟨i,run,is⟩ := Straight.result (core.slice.Slice.partition_point.spec
    plan.fixups_end.closure.Insts.CoreOpsFunctionFnMutTupleShared3FixupBool fixups limit (fixups.val.findIdx behind) within (by
      intro k less
      simp only [plan.fixups_end.closure.Insts.CoreOpsFunctionFnMutTupleShared3FixupBool.call_mut,ok.injEq,Prod.mk.injEq,and_true,decide_eq_decide]
      change (fixups.val[k]).offset.val < limit.val ↔ _
      constructor
      · intro under
        by_contra far
        have there : fixups.val.findIdx behind < fixups.val.length := by omega
        have at_ : behind (fixups.val[fixups.val.findIdx behind]) = true := List.findIdx_getElem (w := there)
        have at_ : limit.val ≤ _ := of_decide_eq_true at_
        by_cases last : fixups.val.findIdx behind = k
        · simp only [last] at at_; omega
        · have := List.pairwise_iff_getElem.mp order _ _ there less (by omega); omega
      · intro before
        have := List.not_of_lt_findIdx before
        exact Nat.lt_of_not_le (of_decide_eq_false (by simpa [behind] using this))))
  refine ⟨i,run,by omega,fun k f less at_ => ?_⟩
  obtain ⟨_,rfl⟩ := List.getElem?_eq_some_iff.mp at_
  have := List.not_of_lt_findIdx (is ▸ less)
  exact Nat.lt_of_not_le (of_decide_eq_false (by simpa [behind] using this))

theorem fixups_end_is {s : Span} {fixups : Slice Fixup} {start e : Std.Usize} (sum : s.offset.val+s.size.val < 2^64) (inside : start.val ≤ fixups.val.length)
    (order : fixups.val.Pairwise fun f g => f.offset.val ≤ g.offset.val) (run : plan.fixups_end s fixups start = ok (.Ok e)) :
    start.val ≤ e.val ∧ e.val ≤ fixups.val.length ∧ ∀ k f, start.val ≤ k → k < e.val → fixups.val[k]? = some f → Within s f := by
  unfold plan.fixups_end at run
  obtain ⟨limit,checked,wraps,is⟩ := Straight.plus64 s.offset s.size (by scalar_tac)
  simp only [lift,checked,wraps,bind_ok] at run
  obtain ⟨i,search,far,under⟩ := end_found order limit
  simp only [search,bind_ok] at run
  generalize ended : core.cmp.impls.OrdUsize.max i start = d at run
  have most : d.val = max i.val start.val := by
    rw [← ended]; simp only [core.cmp.impls.OrdUsize.max]; split <;> rename_i h <;> simp at h <;> omega
  have found : start.val ≤ d.val ∧ d.val ≤ fixups.val.length ∧ ∀ k f, start.val ≤ k → k < d.val → fixups.val[k]? = some f → f.offset.val < limit.val :=
    ⟨by omega,by omega,fun k f a b => under k f (by omega)⟩
  have first : start.val < d.val → ∃ f, fixups.val[start.val]? = some f ∧ (s.offset.val ≤ f.offset.val → ok (core.result.Result.Ok d) = (ok (.Ok e) : Result (core.result.Result _ SharedTypes.bald_macho_chain_encoding.error.PlanError))) ∧
      s.offset.val ≤ f.offset.val := by
    intro less
    rw [ite_eq_left (show start < d from less)] at run
    obtain ⟨f,h1,run⟩ := bound run
    split at run
    · cases same run
    · rename_i high
      exact ⟨f,at_index h1,fun _ => run,Nat.le_of_not_lt high⟩
  obtain rfl : d = e := by
    by_cases less : start.val < d.val
    · obtain ⟨_,_,h,low⟩ := first less
      have := same (h low); cases this; rfl
    · rw [ite_eq_right (show ¬ start < d from less)] at run
      have := same run; cases this; rfl
  refine ⟨found.1,found.2.1,fun k f a b at_ => ⟨?_,by have := found.2.2 k f a b at_; omega⟩⟩
  obtain ⟨g,at',_,low⟩ := first (by omega)
  by_cases last : k = start.val
  · subst last; rw [at'] at at_; cases at_; exact low
  · obtain ⟨l1,rfl⟩ := List.getElem?_eq_some_iff.mp at'
    obtain ⟨l2,rfl⟩ := List.getElem?_eq_some_iff.mp at_
    exact Nat.le_trans low (List.pairwise_iff_getElem.mp order _ _ l1 l2 (by omega))
#print axioms fixups_end_is

/-! ## All chains -/

/-- Bytes stay if the words go elsewhere. -/
theorem holds_kept {b : ByteArray} {r : List Write} (ok_ : apart b.size r) : ∀ {l : List UInt8} {p : Nat},
    (∀ w ∈ r, p+l.length ≤ w.position ∨ w.position+w.bytes.length ≤ p) → Holds b p l → Holds (putAll b r) p l
  | [], p, _, h => by
    have := (putAll_other ok_).1
    simp only [Holds] at h ⊢; omega
  | c :: l, p, far, h => by
    obtain ⟨size,other⟩ := putAll_other ok_
    obtain ⟨less,byte,rest⟩ := h
    refine ⟨by omega,?_,holds_kept ok_ (fun w m => ?_) rest⟩
    · rw [other p fun w m => ?_]
      · exact byte
      · have := far w m; simp only [List.length_cons] at this; omega
    · have := far w m; simp only [List.length_cons] at this; omega

theorem chain_words {fmt : Format} {limit : Nat} : ∀ {g : List (Nat × Slot)} {words}, MachoLink.Tables.Chain.chain fmt limit g = .ok words →
    ∀ w ∈ words, ∃ x ∈ g, w.position = x.1 ∧ w.bytes.length = 8
  | [], _, h => by simp only [MachoLink.Tables.Chain.chain,Except.ok.injEq] at h; simp [← h]
  | (p,s) :: r, _, h => by
    simp only [MachoLink.Tables.Chain.chain,CoreLink.bind_ok,CoreLink.require_ok,MachoLink.Tables.pure_ok] at h
    obtain ⟨_,_,next,_,w,_,later,hl,rfl⟩ := h
    intro x m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_,List.mem_cons_self ..,rfl,by simp⟩
    · obtain ⟨y,m,is⟩ := chain_words hl x m
      exact ⟨y,List.mem_cons_of_mem _ m,is⟩

theorem page_words {fmt : Format} {size : Nat} : ∀ {groups : List (List (Nat × Slot))} {start starts words}, pageStarts fmt size start groups = .ok (starts,words) →
    ∀ w ∈ words, ∃ x ∈ groups.flatten, w.position = x.1 ∧ w.bytes.length = 8
  | [], _, _, _, h => by simp only [pageStarts,Except.ok.injEq,Prod.mk.injEq] at h; simp [← h.2]
  | g :: r, start, _, _, h => by
    simp only [pageStarts,CoreLink.bind_ok,MachoLink.Tables.pure_ok,Prod.mk.injEq] at h
    obtain ⟨first,_,words,hw,⟨_,_⟩,hr,rfl,rfl⟩ := h
    intro w m
    rcases List.mem_append.mp m with m | m
    · obtain ⟨x,m,is⟩ := chain_words hw w m; exact ⟨x,by simp [m],is⟩
    · obtain ⟨x,m,is⟩ := page_words hr w m; exact ⟨x,by rw [List.flatten_cons]; exact List.mem_append_right _ m,is⟩

theorem pointers_from {absolute arm : Bool} {base : Std.U64} {s : Span} : ∀ {fs : List Fixup} {rs : List (Option Record)} {x},
    x ∈ pointers absolute arm base s fs rs → ∃ f ∈ fs, x.1 = place s f
  | [], _, _, h => by simp [pointers] at h
  | f :: fs, rs, x, h => by
    rw [pointers] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨f,List.mem_cons_self ..,rfl⟩
    · obtain ⟨g,m,is⟩ := pointers_from h; exact ⟨g,List.mem_cons_of_mem _ m,is⟩

/-- The chains of a segment are in the file: its pages start as `starts` says, and the words are those of `fs`. -/
def Written (enc : SharedTypes.bald_macho_chain_encoding.Encoding) (fmt : Format) (b : ByteArray) (s : Span) (fs : List Fixup) (rs : List (Option Record)) (starts : List Std.U16) : Prop :=
  ∃ words, pageStarts fmt enc.page_size.val s.file_offset.val (paged enc.page_size.val starts.length s.file_offset.val (pointers enc.absolute enc.arm64e enc.base s fs rs)) =
    .ok (starts.map UScalar.val,words) ∧ (∀ w ∈ words, Holds b w.position w.bytes) ∧
    (starts ≠ [] → starts.length ≤ 65535 ∧ ∃ f ∈ fs, (starts.length-1)*enc.page_size.val ≤ f.offset.val-s.offset.val)

/-- The places of fixups in different segments don't overlap. -/
def Separate (segs : List Span) (fixups : List Fixup) : Prop := ∀ (i j : Nat) s t f g, segs[i]? = some s → segs[j]? = some t → i ≠ j → f ∈ fixups → g ∈ fixups →
  Within s f → Within t g → place s f+8 ≤ place t g ∨ place t g+8 ≤ place s f

/-- Words of one segment leave those of another alone. -/
theorem Written.kept {enc : SharedTypes.bald_macho_chain_encoding.Encoding} {fmt : Format} {b : ByteArray} {s t : Span} {fs gs : List Fixup} {rs : List (Option Record)} {starts : List Std.U16} {r : List Write}
    (h : Written enc fmt b s fs rs starts) (ok_ : apart b.size r) (from_ : ∀ w ∈ r, ∃ g ∈ gs, w.position = place t g ∧ w.bytes.length = 8)
    (far : ∀ f ∈ fs, ∀ g ∈ gs, place s f+8 ≤ place t g ∨ place t g+8 ≤ place s f) : Written enc fmt (putAll b r) s fs rs starts := by
  obtain ⟨words,starts_,held,ends⟩ := h
  refine ⟨words,starts_,fun w m => holds_kept ok_ (fun v n => ?_) (held w m),ends⟩
  obtain ⟨x,mx,at_,long⟩ := page_words starts_ w m
  rw [MachoLink.Tables.Chain.paged_flatten] at mx
  obtain ⟨f,mf,is⟩ := pointers_from mx
  obtain ⟨g,mg,at',long'⟩ := from_ v n
  have := far f mf g mg
  omega

theorem chain_is {enc : SharedTypes.bald_macho_chain_encoding.Encoding} {fmt : Format} {image image' : Slice Std.U8} {s : Span} {fixups : Slice Fixup} {records : Slice (Option Record)} {starts : alloc.vec.Vec Std.U16}
    (ready : Ready enc.arm64e s fixups.val records.val) (is : fmt.arm64e = enc.arm64e) (by_ : fmt.stride = MachoChainedSteps.stride enc.arm64e)
    (two : 2 ≤ enc.page_size.val) (small : enc.page_size.val < 2^63) (run : plan.chain enc image s fixups records = ok (.Ok starts,image')) :
    Written enc fmt (whole image') s fixups.val records.val starts.val ∧ ∃ r, apart (whole image).size r ∧ whole image' = putAll (whole image) r ∧
      ∀ w ∈ r, ∃ g ∈ fixups.val, w.position = place s g ∧ w.bytes.length = 8 := by
  have run : pages.chain_segment enc.absolute image s fixups records enc.page_size enc.arm64e enc.base = ok (.Ok starts,image') := by
    unfold plan.chain at run
    cases h : enc.absolute <;> simpa [h] using run
  obtain ⟨words,made,ap,stored⟩ := MachoChainedSegment.segment (fmt := fmt) ready is by_ two small run
  have ap : apart (whole image).size words := by simpa using ap
  refine ⟨⟨words,made,fun w m => by rw [stored]; exact putAll_holds ap w m,MachoChainedSegment.segment_ends ready two small run⟩,words,ap,stored,fun w m => ?_⟩
  obtain ⟨x,mx,at_,long⟩ := page_words made w m
  rw [MachoLink.Tables.Chain.paged_flatten] at mx
  obtain ⟨f,mf,is⟩ := pointers_from mx
  exact ⟨f,mf,at_.trans is,long⟩
#print axioms chain_is

/-- Part of a list. -/
def part {α : Type} (l : List α) (c : Nat × Nat) : List α := (l.drop c.1).take (c.2-c.1)

theorem sliced {α : Type} {l r : Slice α} {a e : Std.Usize} (run : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice α) l ⟨a,e⟩ = ok r) :
    r.val = part l.val (a.val,e.val) := by
  have run : core.slice.index.SliceIndexRangeUsizeSlice.index ⟨a,e⟩ l = ok r := run
  unfold core.slice.index.SliceIndexRangeUsizeSlice.index at run
  split at run
  · cases same run; simp [part,List.slice]
  · simp at run

theorem fresh_copy {T : Type} (i : core.clone.Clone T) : (core.clone.CloneallocvecVec i).clone (alloc.vec.Vec.new T) = ok (alloc.vec.Vec.new T) := by
  show alloc.vec.CloneVec.clone i _ = _
  have empty : (alloc.vec.Vec.new T).slice.val = [] := by simp [alloc.vec.Vec.new,alloc.vec.Vec.from]
  obtain ⟨s,run,same_⟩ := Straight.result (Slice.clone_spec (clone := i.clone) (s := (alloc.vec.Vec.new T).slice) (by rw [empty]; simp))
  unfold alloc.vec.CloneVec.clone
  rw [run,bind_tc_ok,← same_]

theorem part_none {α : Type} (l : List α) (a : Nat) : part l (a,a) = [] := by simp [part]

theorem part_next {α : Type} (l : List α) {a e : Nat} (le : a ≤ e) : l.take a++part l (a,e) = l.take e := by
  unfold part
  rw [← List.take_add]; congr 1; simp only; omega

theorem part_mem {α : Type} {l : List α} {a e : Nat} {x : α} (m : x ∈ part l (a,e)) : ∃ k, a ≤ k ∧ k < e ∧ l[k]? = some x := by
  unfold part at m
  obtain ⟨k,at_⟩ := List.getElem?_of_mem m
  rw [List.getElem?_take] at at_
  split at at_
  · rw [List.getElem?_drop] at at_
    exact ⟨a+k,by omega,by simp only at *; omega,at_⟩
  · cases at_

/-- **The chains of all segments are in the file**, and each fixup is in the chain of its segment. -/
theorem chain_segments_is {image image' : Slice Std.U8} {segs : Slice Span} {order : Slice Pair} {fixups : Slice Fixup} {records : Slice (Option Record)} {enc : SharedTypes.bald_macho_chain_encoding.Encoding}
    {fmt : Format} {pages1 : alloc.vec.Vec (alloc.vec.Vec Std.U16)}
    (every : (order.val.map (·.2.val)).Perm (List.range segs.val.length)) (sums : ∀ s ∈ segs.val, s.offset.val+s.size.val < 2^64)
    (sorted_ : fixups.val.Pairwise fun f g => f.offset.val ≤ g.offset.val) (long : records.val.length = fixups.val.length)
    (alone : enc.arm64e = false → ∀ f ∈ fixups.val, f.auth = none) (few : ∀ r, some r ∈ records.val → r.val < 2^24)
    (apart_ : Separate segs.val fixups.val) (is : fmt.arm64e = enc.arm64e) (by_ : fmt.stride = MachoChainedSteps.stride enc.arm64e)
    (two : 2 ≤ enc.page_size.val) (small : enc.page_size.val < 2^63)
    (run : plan.chain_segments image segs order fixups records enc = ok (.Ok pages1,image')) :
    (whole image').size = (whole image).size ∧ pages1.val.length = segs.val.length ∧ ∃ cut : Nat → Nat × Nat,
      (∀ (i : Nat) s, segs.val[i]? = some s → (∀ f ∈ part fixups.val (cut i), Within s f) ∧
        ∃ starts, pages1.val[i]? = some starts ∧ Written enc fmt (whole image') s (part fixups.val (cut i)) (part records.val (cut i)) starts.val) ∧
      ((List.range segs.val.length).flatMap fun i => part (fixups.val.zip records.val) (cut i)).Perm (fixups.val.zip records.val) := by
  unfold plan.chain_segments at run
  obtain ⟨blank,h1,run⟩ := bound run
  obtain ⟨b',h2,blank_,_⟩ := Straight.result (alloc.vec.from_elem_global_spec (core.clone.CloneallocvecVec core.clone.CloneU16) (alloc.vec.Vec.new Std.U16) (Slice.len segs) (fresh_copy _))
  cases same (h1.symm.trans h2)
  obtain ⟨i,at_,run⟩ := bound run
  obtain rfl : ⟨order,0⟩ = i := same at_
  have once : (order.val.map (·.2.val)).Nodup := every.nodup_iff.mpr List.nodup_range
  unfold plan.chain_segments_loop at run
  refine PartialPicks.sweeps (it := core.iter.traits.iterator.IteratorSliceIter _) (xs := order.val)
    (pack := fun i (s : Slice Std.U8 × alloc.vec.Vec (alloc.vec.Vec Std.U16) × Std.Usize) => (i,s.1,s.2.1,s.2.2))
    (fun rest s => ∃ done_ cut, order.val = done_++rest ∧ (whole s.1).size = (whole image).size ∧ s.2.1.val.length = segs.val.length ∧ s.2.2.val ≤ fixups.val.length ∧
      (∀ i < segs.val.length, i ∉ done_.map (·.2.val) → ∃ v, s.2.1.val[i]? = some v ∧ v.val = []) ∧
      (∀ i ∈ done_.map (·.2.val), ∀ x, segs.val[i]? = some x → (∀ f ∈ part fixups.val (cut i), Within x f) ∧
        ∃ starts, s.2.1.val[i]? = some starts ∧ Written enc fmt (whole s.1) x (part fixups.val (cut i)) (part records.val (cut i)) starts.val) ∧
      (done_.map (·.2.val)).flatMap (fun i => part (fixups.val.zip records.val) (cut i)) = (fixups.val.zip records.val).take s.2.2.val)
    (fun b => ∀ p, b.1 = .Ok p → (whole b.2).size = (whole image).size ∧ p.val.length = segs.val.length ∧ ∃ cut : Nat → Nat × Nat,
      (∀ (i : Nat) s, segs.val[i]? = some s → (∀ f ∈ part fixups.val (cut i), Within s f) ∧
        ∃ starts, p.val[i]? = some starts ∧ Written enc fmt (whole b.2) s (part fixups.val (cut i)) (part records.val (cut i)) starts.val) ∧
      ((List.range segs.val.length).flatMap fun i => part (fixups.val.zip records.val) (cut i)).Perm (fixups.val.zip records.val))
    ?_ ?_ (core.iter.traits.iterator.Iterator.Yields.ofSlice order 0) (s := (image,blank,0#usize))
    ⟨[],fun _ => (0,0),rfl,rfl,by simp [blank_],Nat.zero_le _,fun i lt _ => ⟨alloc.vec.Vec.new _,by simp only [blank_]; rw [List.getElem?_replicate]; simp [lt],by simp [alloc.vec.Vec.new]⟩,by simp,by simp⟩ run _ rfl
  · rintro i j ⟨o,k⟩ rest ⟨img,pages1,cursor⟩ r next ⟨done_,cut,parts,size,count,inside,blank,each,covers⟩ h
    have h : plan.chain_segments_loop.body segs fixups records enc i img pages1 cursor = ok r := h
    unfold plan.chain_segments_loop.body at h
    rw [show core.slice.iter.IteratorSliceIter.next i = _ from next] at h
    simp only [bind_ok,uncurry_apply_pair] at h
    simp only at size count inside blank each covers
    obtain ⟨x,h1,h⟩ := bound h
    have here := at_index h1
    have lt : k.val < segs.val.length := (List.getElem?_eq_some_iff.mp here).1
    have fresh : k.val ∉ done_.map (·.2.val) := by
      rw [parts,List.map_append,List.map_cons] at once
      exact fun m => (List.nodup_append.mp once).2.2 _ m _ (List.mem_cons_self ..) rfl
    have parts' : order.val = (done_++[(o,k)])++rest := by rw [parts]; simp
    have old {i : Nat} (m : i ∈ done_.map (·.2.val)) (c : Nat × Nat) : Function.update cut k.val c i = cut i := Function.update_of_ne (fun e => fresh (by rw [← e]; exact m)) ..
    have joined (c : Nat × Nat) : ((done_++[(o,k)]).map (·.2.val)).flatMap (fun i => part (fixups.val.zip records.val) (Function.update cut k.val c i)) =
        (fixups.val.zip records.val).take cursor.val++part (fixups.val.zip records.val) c := by
      rw [List.map_append,List.flatMap_append,← covers]
      congr 1
      · exact List.flatMap_congr fun i m => by rw [old m]
      · simp
    split at h
    · -- An empty segment has no fixups.
      cases same h
      refine .inl ⟨(img,pages1,cursor),rfl,done_++[(o,k)],Function.update cut k.val (cursor.val,cursor.val),parts',size,count,inside,fun i lt no_ => ?_,fun i m x' at_ => ?_,?_⟩
      · exact blank i lt fun m => no_ (by rw [List.map_append]; exact List.mem_append_left _ m)
      · rw [List.map_append,List.mem_append] at m
        by_cases e : i = k.val
        · subst e
          rw [Function.update_self,part_none,part_none]
          obtain ⟨v,there,empty⟩ := blank _ lt fresh
          refine ⟨by simp,v,there,[],?_,by simp,by rw [empty]; simp⟩
          rw [empty]; simp [pointers,paged,pageStarts]
        · rw [Function.update_of_ne e]
          exact each i (m.resolve_right fun m => e (by simpa using m)) x' at_
      · rw [joined,part_none,List.append_nil]
    · obtain ⟨r1,h2,h⟩ := bound h
      cases r1 with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from] at h
        subst h; exact .inr ⟨_,rfl,nofun⟩
      | Ok e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
        obtain ⟨own,h3,h⟩ := bound h
        obtain ⟨mine,h4,h⟩ := bound h
        obtain ⟨⟨r1,img'⟩,h5,h⟩ := bound h
        simp only [uncurry_apply_pair] at h
        cases r1 with
        | Err e => cases same h; exact .inr ⟨_,rfl,nofun⟩
        | Ok starts =>
          obtain ⟨⟨_,back⟩,h6,h⟩ := bound h
          cases same h
          obtain ⟨from_,to_,within⟩ := fixups_end_is (sums x (List.mem_of_getElem? here)) inside sorted_ h2
          have i3 := sliced h3
          have i4 := sliced h4
          have set_ := (got_mut _ h6).2 starts
          have inner : ∀ f ∈ part fixups.val (cursor.val,e.val), Within x f := fun f m => by
            obtain ⟨n,a,b,at_⟩ := part_mem m
            exact within n f a b at_
          have ready : Ready enc.arm64e x own.val mine.val := by
            rw [i3,i4]
            exact ⟨fun f m => (inner f m).1,(sorted_.sublist (List.drop_sublist ..)).sublist (List.take_sublist ..),
              fun h f m => alone h f (List.mem_of_mem_drop (List.mem_of_mem_take m)),fun r m => few r (List.mem_of_mem_drop (List.mem_of_mem_take m))⟩
          obtain ⟨written,words,ok_,stored,places⟩ := chain_is ready is by_ two small h5
          rw [i3] at places
          rw [i3,i4] at written
          have size' : (whole img').size = (whole img).size := by rw [stored]; exact (putAll_other ok_).1
          refine .inl ⟨(img',back starts,e),rfl,done_++[(o,k)],Function.update cut k.val (cursor.val,e.val),parts',size'.trans size,by simp only [set_,List.length_set]; exact count,to_,
            fun i lt no_ => ?_,fun i m x' at_ => ?_,?_⟩
          · simp only [set_]
            have ne : k.val ≠ i := fun h => no_ (by subst h; simp)
            rw [List.getElem?_set_ne ne]
            exact blank i lt fun m => no_ (by rw [List.map_append]; exact List.mem_append_left _ m)
          · rw [List.map_append,List.mem_append] at m
            simp only [set_]
            by_cases h : i = k.val
            · subst h
              rw [here] at at_; cases at_
              rw [Function.update_self]
              exact ⟨inner,starts,by rw [List.getElem?_set_self (by omega)],written⟩
            · rw [Function.update_of_ne h,List.getElem?_set_ne (fun e => h e.symm)]
              obtain ⟨w,s0,there,old_⟩ := each i (m.resolve_right fun m => h (by simpa using m)) x' at_
              refine ⟨w,s0,there,?_⟩
              rw [stored]
              refine old_.kept ok_ places fun f mf g mg => ?_
              exact apart_ i k.val x' x f g at_ here h (List.mem_of_mem_drop (List.mem_of_mem_take mf)) (List.mem_of_mem_drop (List.mem_of_mem_take mg)) (w f mf) (inner g mg)
          · rw [joined,part_next _ from_]
  · rintro i j ⟨img,pages1,cursor⟩ r next ⟨done_,cut,parts,size,count,inside,blank,each,covers⟩ h
    have h : plan.chain_segments_loop.body segs fixups records enc i img pages1 cursor = ok r := h
    unfold plan.chain_segments_loop.body at h
    rw [show core.slice.iter.IteratorSliceIter.next i = _ from next] at h
    simp only [bind_ok,uncurry_apply_pair] at h
    split at h
    · obtain ⟨_,_,h⟩ := bound h
      cases same h; exact ⟨_,rfl,nofun⟩
    · rename_i done'
      cases same h
      refine ⟨_,rfl,?_⟩
      rintro p ⟨⟩
      have all : done_ = order.val := by rw [parts]; simp
      subst all
      have end_ : cursor.val = fixups.val.length := by
        simpa using done'
      refine ⟨size,count,cut,fun i x at_ => each i ?_ x at_,?_⟩
      · exact every.mem_iff.mpr (List.mem_range.mpr (List.getElem?_eq_some_iff.mp at_).1)
      · have : (fixups.val.zip records.val).take cursor.val = fixups.val.zip records.val := List.take_of_length_le (by rw [List.length_zip]; omega)
        rw [this] at covers
        exact (List.Perm.flatMap_right _ every.symm).trans (List.Perm.of_eq covers)
#print axioms chain_segments_is

end MachoChainedSpread
