import ScanWait
import SegmentClaims

/-! Which member `later_provider` finds: the next one of the same archive that defines the name. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open PartialLoop
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace ScanBehind
open SeedNeeds (Entry)
open ServeStep (Member)

private theorem ok_inj {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

/-- What a search returns, if the iterator gives `Item` one after the other from place `n` on. -/
theorem find_gives {I P T : Type} {it : core.iter.traits.iterator.Iterator I T} {pred : core.ops.function.FnMut P T Bool} {p : P} {At : Nat → I → Prop}
    {Item : Nat → T → Prop} {End : Nat → Prop} {Q : T → Prop} (next : ∀ n i x i', At n i → it.next i = ok (x,i') → match x with | none => End n | some a => Item n a ∧ At (n+1) i')
    (asks : ∀ a b p', pred.call_mut p a = ok (b,p') → p' = p ∧ (b = true ↔ Q a)) {n : Nat} {i : I} (at_ : At n i) {r : Option T} {i' : I}
    (run : core.iter.traits.iterator.Iterator.find.default it pred i p = ok (r,i')) :
    ∃ k, n ≤ k ∧ (∀ m, n ≤ m → m < k → ∃ a, Item m a ∧ ¬Q a) ∧ match (generalizing := false) r with | none => End k | some a => Item k a ∧ Q a := by
  unfold core.iter.traits.iterator.Iterator.find.default at run
  refine Gives.loops (fun x => x.2 = p ∧ ∃ k, n ≤ k ∧ At k x.1 ∧ ∀ m, n ≤ m → m < k → ∃ a, Item m a ∧ ¬Q a)
    (post := fun y => ∃ k, n ≤ k ∧ (∀ m, n ≤ m → m < k → ∃ a, Item m a ∧ ¬Q a) ∧ match (generalizing := false) y.1 with | none => End k | some a => Item k a ∧ Q a)
    ?_ ⟨rfl,n,Nat.le_refl _,at_,fun m h1 h2 => by omega⟩ _ run
  rintro ⟨i,q⟩ ⟨rfl,k,le,at_,before⟩ y step
  dsimp only at step at_
  obtain ⟨⟨x,j⟩,h1,step⟩ := bound step
  have got := next k i x j at_ h1
  cases x with
  | none => cases ok_inj step; exact ⟨k,le,before,got⟩
  | some a =>
    obtain ⟨⟨yes,q'⟩,h2,step⟩ := bound step
    obtain ⟨rfl,tells⟩ := asks _ _ _ h2
    cases yes with
    | true => cases ok_inj step; exact ⟨k,le,before,got.1,tells.mp rfl⟩
    | false =>
      cases ok_inj step
      refine ⟨rfl,k+1,by omega,got.2,fun m h3 h4 => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h4) with lt | rfl
      · exact before m h3 lt
      · exact ⟨a,got.1,fun h => by cases tells.mpr h⟩

section
variable {M : Type} (inst : core.ops.function.Fn M Std.Usize (Option Member)) (members : M)

/-- The iterator over a member's rows. -/
private theorem pairs {A B : Type} {s : Slice A} {t : Slice B} (n : Nat) (e : core.iter.adapters.enumerate.Enumerate (core.iter.adapters.zip.Zip (core.slice.iter.Iter A) (core.slice.iter.Iter B)))
    (x : Option (Std.Usize × A × B)) (e') (at_ : e.iter.fst = ⟨s,n⟩ ∧ e.iter.snd = ⟨t,n⟩)
    (step : (core.iter.traits.iterator.IteratorEnumerate (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair
      (core.iter.traits.iterator.IteratorSliceIter A) (core.iter.traits.iterator.IteratorSliceIter B))).next e = ok (x,e')) :
    match (generalizing := false) x with
    | none => s.val[n]? = none ∨ t.val[n]? = none
    | some a => (s.val[n]? = some a.2.1 ∧ t.val[n]? = some a.2.2) ∧ e'.iter.fst = ⟨s,n+1⟩ ∧ e'.iter.snd = ⟨t,n+1⟩ := by
  obtain ⟨⟨i1,i2⟩,c⟩ := e
  obtain ⟨rfl,rfl⟩ := at_
  change core.iter.adapters.enumerate.IteratorEnumerate.next _ _ = _ at step
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next at step
  obtain ⟨⟨o,z⟩,h1,step⟩ := bound step
  change core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next _ _ _ = _ at h1
  unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next at h1
  obtain ⟨⟨oa,a'⟩,h2,h1⟩ := bound h1
  change core.slice.iter.IteratorSliceIter.next ⟨s,n⟩ = _ at h2
  unfold core.slice.iter.IteratorSliceIter.next at h2
  split at h2
  · rename_i lt
    cases ok_inj h2
    obtain ⟨⟨ob,b'⟩,h3,h1⟩ := bound h1
    change core.slice.iter.IteratorSliceIter.next ⟨t,n⟩ = _ at h3
    unfold core.slice.iter.IteratorSliceIter.next at h3
    split at h3
    · rename_i lt'
      cases ok_inj h3
      cases ok_inj h1
      obtain ⟨c',_,step⟩ := bound step
      cases ok_inj step
      exact ⟨⟨List.getElem?_eq_getElem lt,List.getElem?_eq_getElem lt'⟩,rfl,rfl⟩
    · rename_i ge
      cases ok_inj h3
      cases ok_inj h1
      cases ok_inj step
      exact .inr (List.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt ge))
  · rename_i ge
    cases ok_inj h2
    cases ok_inj h1
    cases ok_inj step
    exact .inl (List.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt ge))

/-- What `defines` asks of a row. -/
private theorem asked {k : Std.Usize} {data : Slice bald_input_facts.member.GsymMeta} (a : Std.Usize × bald_input_facts.member.LazySym × Option bald_resolve_lazy_table.EntryRef) (b : Bool) (p')
    (step : (bald_resolve_extract_chosen.defines.closure_2.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizePairShared16LazySymShared18OptionEntryRefBool inst).call_mut
      (k,(false,()),data) a = ok (b,p')) :
    p' = (k,(false,()),data) ∧ (b = true ↔ SegmentClaims.Defining a.2.1 ∧ ∃ e, a.2.2 = some e ∧ e.key = ok k) := by
  obtain ⟨c,x,s⟩ := a
  change bald_resolve_extract_chosen.defines.closure_2.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizePairShared16LazySymShared18OptionEntryRefBool.call_mut inst (k,(false,()),data) (c,x,s) = ok (b,p') at step
  unfold bald_resolve_extract_chosen.defines.closure_2.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizePairShared16LazySymShared18OptionEntryRefBool.call_mut at step
  obtain ⟨b1,h1,step⟩ := bound step
  have same : b1 = true ↔ ∃ e, s = some e ∧ e.key = ok k := by
    cases s with
    | none => cases ok_inj (show ok false = ok b1 from h1); simp
    | some e =>
      change bald_resolve_extract_chosen.defines.closure_2.closure.closure.Insts.CoreOpsFunctionFnOnceTupleEntryRefBool.call_once inst k e = ok b1 at h1
      unfold bald_resolve_extract_chosen.defines.closure_2.closure.closure.Insts.CoreOpsFunctionFnOnceTupleEntryRefBool.call_once at h1
      obtain ⟨n,h2,h1⟩ := bound h1
      cases ok_inj h1
      have h2 : e.key = ok n := h2
      simp [h2]
  cases b1 with
  | false =>
    cases ok_inj step
    refine ⟨rfl,by simp,fun ⟨_,h⟩ => by cases same.mpr h⟩
  | true =>
    simp only [ite_true] at step
    obtain ⟨o,_,step⟩ := bound step
    obtain ⟨b2,h2,step⟩ := bound step
    cases ok_inj step
    refine ⟨rfl,?_⟩
    have := same.mp rfl
    unfold bald_resolve_extract_chosen.defines.closure_1.Insts.CoreOpsFunctionFnPairShared6LazySymOptionShared8GsymMetaBool.call at h2
    cases x <;> cases ok_inj h2 <;> simp [SegmentClaims.Defining,this]

/-- `provides` says whether the member defines the name. -/
theorem provides_exact {i : Std.Usize} {q : Entry} (plain : q.upgrade_common = false) {k : Std.Usize} (key : q.entry.key = ok k) {b : Bool}
    (run : bald_resolve_extract_chosen.provides inst members i q = ok b) : b = true ↔ SegmentClaims.Defines inst members i k := by
  unfold bald_resolve_extract_chosen.provides at run
  obtain ⟨k',h1,run⟩ := bound run
  cases ok_inj (h1.symm.trans key)
  rw [plain] at run
  unfold bald_resolve_extract_chosen.defines at run
  obtain ⟨o,h2,run⟩ := bound run
  cases o with
  | none =>
    cases ok_inj (show ok false = ok b from run)
    exact ⟨fun h => (by cases h),fun ⟨row,h,_⟩ => by cases ok_inj (h2.symm.trans h)⟩
  | some row =>
    obtain ⟨syms,data,names⟩ := row
    change bald_resolve_extract_chosen.defines.closure_2.Insts.CoreOpsFunctionFnOnceTupleTupleShared1SliceLazySymShared3SliceGsymMetaShared4SliceOptionEntryRefBool.call_once inst (k,false,()) (syms,data,names) = ok b at run
    unfold bald_resolve_extract_chosen.defines.closure_2.Insts.CoreOpsFunctionFnOnceTupleTupleShared1SliceLazySymShared3SliceGsymMetaShared4SliceOptionEntryRefBool.call_once at run
    obtain ⟨i1,h3,run⟩ := bound run
    cases ok_inj (show ok (⟨syms,0⟩ : core.slice.iter.Iter _) = ok i1 from h3)
    obtain ⟨z,h4,run⟩ := bound run
    have h4 : ok (⟨⟨syms,0⟩,⟨names,0⟩⟩ : core.iter.adapters.zip.Zip (core.slice.iter.Iter _) (core.slice.iter.Iter _)) = ok z := by
      simpa only [core.iter.traits.iterator.Iterator.zip.trait_default,core.iter.traits.iterator.Iterator.zip.default,
        SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok] using h4
    cases ok_inj h4
    obtain ⟨e,h5,run⟩ := bound run
    cases ok_inj (show ok (⟨⟨⟨syms,0⟩,⟨names,0⟩⟩,0#usize⟩ : core.iter.adapters.enumerate.Enumerate _) = ok e from h5)
    obtain ⟨⟨b1,_⟩,h6,run⟩ := bound run
    cases ok_inj run
    unfold core.iter.traits.iterator.Iterator.any.default at h6
    obtain ⟨⟨r,rest⟩,h6,fin⟩ := bound h6
    cases ok_inj fin
    obtain ⟨n,_,before,here⟩ := find_gives
      (At := fun n (e : core.iter.adapters.enumerate.Enumerate (core.iter.adapters.zip.Zip (core.slice.iter.Iter _) (core.slice.iter.Iter _))) =>
        e.iter.fst = ⟨syms,n⟩ ∧ e.iter.snd = ⟨names,n⟩)
      (Item := fun n (a : Std.Usize × bald_input_facts.member.LazySym × Option bald_resolve_lazy_table.EntryRef) => syms.val[n]? = some a.2.1 ∧ names.val[n]? = some a.2.2)
      (End := fun n => syms.val[n]? = none ∨ names.val[n]? = none)
      (Q := fun a => SegmentClaims.Defining a.2.1 ∧ ∃ e, a.2.2 = some e ∧ e.key = ok k) (n := 0) (fun n e x e' h step => by have := pairs n e x e' h step; cases x <;> exact this) (asked inst) ⟨rfl,rfl⟩ h6
    constructor
    · intro hit
      cases r with
      | none => cases hit
      | some a =>
        obtain ⟨⟨h7,h8⟩,def_,e,h9,h10⟩ := here
        exact ⟨_,h2,n,a.2.1,e,h7,def_,by rw [← h9]; exact h8,h10⟩
    · rintro ⟨row,h7,m,x,e,h8,def_,h9,h10⟩
      cases Option.some.inj (ok_inj (h2.symm.trans h7))
      cases r with
      | some _ => rfl
      | none =>
        exfalso
        rcases Nat.lt_or_ge m n with lt | ge
        · obtain ⟨a,⟨h11,h12⟩,no⟩ := before m (Nat.zero_le _) lt
          rw [h8] at h11; cases h11
          rw [h9] at h12
          exact no ⟨def_,e,(Option.some.inj h12).symm,h10⟩
        · rcases here with h | h
          · have := List.getElem?_eq_none_iff.mp h
            have := (List.getElem?_eq_some_iff.mp h8).1
            dsimp only at *; omega
          · have := List.getElem?_eq_none_iff.mp h
            have := (List.getElem?_eq_some_iff.mp h9).1
            dsimp only at *; omega

/-- The next number, with or without overflow checks. -/
private theorem one_more {i j : Std.Usize} (room : i.val + 1 ≤ Std.Usize.max) (h : i + 1#usize = ok j ∨ lift (Std.Usize.wrapping_add i 1#usize) = ok j) : j.val = i.val + 1 := by
  obtain ⟨z,checked,wraps,v⟩ := Straight.plusSize i 1#usize (by simpa using room)
  rcases h with h | h
  · cases ok_inj (checked.symm.trans h); exact v
  · cases ok_inj (show ok _ = ok j from h); rw [wraps]; exact v

/-- One step of a range. -/
private theorem range_next {lo hi : Std.Usize} {x} {r : core.ops.range.Range Std.Usize}
    (h : core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (x,r)) :
    (hi.val ≤ lo.val ∧ x = none) ∨ (lo.val < hi.val ∧ x = some lo ∧ r.start.val = lo.val + 1 ∧ r.end = hi) := by
  by_cases lt : lo.val < hi.val
  · obtain ⟨⟨a,b⟩,run,rfl,v,rfl⟩ := Straight.result (core.iter.range.IteratorRange.next_Usize_some_spec ⟨lo,hi⟩ lt)
    cases ok_inj (run.symm.trans h)
    exact .inr ⟨lt,rfl,v,rfl⟩
  · have : core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (none,⟨lo,hi⟩) := by
      simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,lt]
    cases ok_inj (this.symm.trans h)
    exact .inl ⟨by omega,rfl⟩

/-- `archive_start` gives the start. -/
theorem start_exact {o : ScanVisits.ScanOrder} {i s : Std.Usize} (run : bald_resolve_extract_pipeline.bald_resolve_scan_order.ScanOrder.archive_start o i = ok s) :
    s.val = ScanVisits.startOf o i.val := by
  unfold bald_resolve_extract_pipeline.bald_resolve_scan_order.ScanOrder.archive_start at run
  obtain ⟨x,h,run⟩ := bound run
  cases ok_inj run
  have h := got x h
  simp [ScanVisits.startOf,ScanReach.startOf,ProviderPick.scan,h]

/-- `later_provider` finds the next member of the archive that defines the name. The members of an archive lie in a row. -/
theorem later_exact {order : ScanVisits.ScanOrder} {q : Entry} (plain : q.upgrade_common = false) {k : Std.Usize} (key : q.entry.key = ok k) {i : Std.Usize} {r} (low : i.val < order.rank.val.length)
    (run : bald_resolve_extract_chosen.later_provider inst members order q i = ok r) :
    match (generalizing := false) r with
    | none => ∀ j : Std.Usize, i.val < j.val → j.val < order.rank.val.length → (∀ n, i.val < n → n ≤ j.val → ScanVisits.startOf order n = ScanVisits.startOf order i.val) →
        ¬SegmentClaims.Defines inst members j k
    | some m => i.val < m.val ∧ ScanVisits.startOf order m.val = ScanVisits.startOf order i.val ∧ SegmentClaims.Defines inst members m k ∧
        ∀ j : Std.Usize, i.val < j.val → j.val < m.val → ¬SegmentClaims.Defines inst members j k := by
  unfold bald_resolve_extract_chosen.later_provider at run
  obtain ⟨st,h1,run⟩ := bound run
  obtain ⟨i1,h2,run⟩ := bound run
  obtain ⟨len,h3,run⟩ := bound run
  obtain ⟨tw,h4,run⟩ := bound run
  obtain ⟨⟨o,_⟩,h5,run⟩ := bound run
  cases ok_inj run
  have next_ : i1.val = i.val + 1 := by
    have room : i.val + 1 ≤ Std.Usize.max := by have := order.rank.property; omega
    exact one_more room (by first | exact .inl h2 | exact .inr h2)
  have size : len.val = order.rank.val.length := by
    cases ok_inj (show ok (alloc.vec.Vec.len order.rank) = ok len from h3); simp
  cases ok_inj (show ok (⟨⟨i1,len⟩,false,(order,st)⟩ : core.iter.adapters.take_while.TakeWhile _ _) = ok tw from h4)
  have start_ := start_exact h1
  obtain ⟨n,_,before,here⟩ := find_gives
    (At := fun n (e : core.iter.adapters.take_while.TakeWhile (core.ops.range.Range Std.Usize) (bald_resolve_extract_chosen.later_provider.closure M)) =>
      e.flag = false ∧ e.predicate = (order,st) ∧ e.iter.start.val = i.val + 1 + n ∧ e.iter.end = len)
    (Item := fun n (a : Std.Usize) => a.val = i.val + 1 + n ∧ a.val < len.val ∧ ScanVisits.startOf order a.val = st.val)
    (End := fun n => len.val ≤ i.val + 1 + n ∨ ScanVisits.startOf order (i.val + 1 + n) ≠ st.val)
    (Q := fun a => SegmentClaims.Defines inst members a k) (n := 0) (by
      rintro n ⟨⟨lo,hi⟩,flag,c⟩ x e' ⟨rfl,rfl,at_,rfl⟩ step
      dsimp only at at_
      unfold core.iter.traits.iterator.IteratorTakeWhile at step
      dsimp only at step
      unfold core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.next at step
      dsimp only at step
      rw [ite_eq_right (by decide)] at step
      obtain ⟨⟨y,it⟩,h6,step⟩ := bound step
      rcases range_next h6 with ⟨le,rfl⟩ | ⟨lt,rfl,r1,r2⟩
      · cases ok_inj step
        exact .inl (show hi.val ≤ _ by omega)
      · obtain ⟨⟨b,p⟩,h7,step⟩ := bound step
        change bald_resolve_extract_chosen.later_provider.closure.Insts.CoreOpsFunctionFnMutTupleShared6UsizeBool.call_mut inst (order,st) lo = ok (b,p) at h7
        unfold bald_resolve_extract_chosen.later_provider.closure.Insts.CoreOpsFunctionFnMutTupleShared6UsizeBool.call_mut at h7
        obtain ⟨s,h8,h7⟩ := bound h7
        cases ok_inj h7
        have := start_exact h8
        by_cases same : s = st
        · simp only [same,decide_true] at step
          cases ok_inj step
          subst same
          exact ⟨⟨at_,lt,this.symm⟩,rfl,rfl,by dsimp only; omega,r2⟩
        · simp only [same,decide_false] at step
          cases ok_inj step
          refine .inr fun e => same ((UScalar.eq_equiv _ _).mpr ?_)
          rw [this,at_]; exact e)
    (by
      intro a b p' step
      change bald_resolve_extract_chosen.later_provider.closure_1.Insts.CoreOpsFunctionFnMutTupleShared7UsizeBool.call_mut inst (members,q) a = ok (b,p') at step
      unfold bald_resolve_extract_chosen.later_provider.closure_1.Insts.CoreOpsFunctionFnMutTupleShared7UsizeBool.call_mut at step
      obtain ⟨b',h6,step⟩ := bound step
      cases ok_inj step
      exact ⟨rfl,provides_exact inst members plain key h6⟩) ⟨rfl,rfl,by simpa using next_,rfl⟩ h5
  cases r with
  | some m =>
    obtain ⟨⟨h6,h7,h8⟩,def_⟩ := here
    refine ⟨by omega,h8.trans start_,def_,fun j h9 h10 => ?_⟩
    obtain ⟨a,⟨h11,_⟩,no⟩ := before (j.val - i.val - 1) (Nat.zero_le _) (by omega)
    rwa [(UScalar.eq_equiv a j).mpr (by omega)] at no
  | none =>
    intro j h6 h7 row
    rcases Nat.lt_or_ge (j.val - i.val - 1) n with lt | ge
    · obtain ⟨a,⟨h11,_⟩,no⟩ := before (j.val - i.val - 1) (Nat.zero_le _) lt
      rwa [(UScalar.eq_equiv a j).mpr (by omega)] at no
    · exfalso
      rcases here with h | h
      · omega
      · exact h ((row _ (by omega) (by omega)).trans start_.symm)
end
#print axioms provides_exact
#print axioms later_exact
end ScanBehind
