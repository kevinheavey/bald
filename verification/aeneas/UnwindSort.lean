import LoopRounds
import ParLaws
import UnwindFinish

/-! Bald sorts its entries by address, and by whether they start a function. In a long list with few addresses it first drops entries
with a key that came before. Either way the first entry of each key leads the others. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_unwind_write
open UnwindMerge (Item Boundary key key_run Ordered)
open UnwindFinish (step_eq)
namespace UnwindSort

set_option linter.unusedSimpArgs false

/-- `l` is `es` in order. Only entries whose key came before may be missing. -/
structure Sorted (es l : List Item) : Prop where
  few : l.length ≤ es.length
  ordered : Ordered l
  from_ : ∀ e ∈ l, e ∈ es
  leads : ∀ k, l.find? (key · = k) = es.find? (key · = k)

theorem key_word {a b : Item} {x y : Std.U64} (hx : entry_key a = ok x) (hy : entry_key b = ok y) : x = y ↔ key a = key b := by
  obtain ⟨_,ra,ia⟩ := key_run a
  obtain ⟨_,rb,ib⟩ := key_run b
  rw [ra,ok.injEq] at hx; rw [rb,ok.injEq] at hy
  subst hx hy
  rw [← ia,← ib]
  exact ⟨fun h => by rw [h],fun h => UScalar.eq_of_val_eq h⟩

/-- A stable sort keeps the first entry of each key in front. -/
theorem stable (es : List Item) : Sorted es (es.mergeSort fun a b => decide (key a ≤ key b)) := by
  have trans : ∀ a b c : Item, decide (key a ≤ key b) = true → decide (key b ≤ key c) = true → decide (key a ≤ key c) = true := by
    simp only [decide_eq_true_eq]; omega
  have total : ∀ a b : Item, (decide (key a ≤ key b) || decide (key b ≤ key a)) = true := by
    simp only [Bool.or_eq_true,decide_eq_true_eq]; omega
  have perm := List.mergeSort_perm es fun a b => decide (key a ≤ key b)
  refine ⟨Nat.le_of_eq perm.length_eq,(List.pairwise_mergeSort trans total es).imp fun h => of_decide_eq_true h,fun e h => perm.mem_iff.mp h,fun k => ?_⟩
  have same : (es.mergeSort fun a b => decide (key a ≤ key b)).filter (fun e => decide (key e = k)) = es.filter fun e => decide (key e = k) := by
    have flat : (es.filter fun e => decide (key e = k)).Pairwise fun a b => decide (key a ≤ key b) = true := by
      rw [List.pairwise_filter]
      refine List.pairwise_of_forall fun a b ha hb => ?_
      simp only [decide_eq_true_eq] at *; omega
    have sub := (List.sublist_mergeSort trans total flat List.filter_sublist).filter fun e => decide (key e = k)
    rw [List.filter_filter] at sub
    simp only [Bool.and_self] at sub
    exact (sub.eq_of_length (perm.filter _).length_eq.symm).symm
  rw [← List.head?_filter,← List.head?_filter,same]

/-- Dropping entries whose key came before, as `retain` does with a set of the keys seen. -/
theorem retained : ∀ (es : List Item) (seen : List Std.U64), ∃ l,
    alloc.vec.retainList sort_entries.closure.Insts.CoreOpsFunctionFnMutTupleShared3UnwindEntryBool ⟨seen⟩ es = ok l ∧ l.Sublist es ∧
      ∀ k, l.find? (key · = k) = if k ∈ seen.map (·.val) then none else es.find? (key · = k)
  | [], seen => ⟨[],rfl,.refl _,fun k => by simp⟩
  | e :: es, seen => by
    obtain ⟨w,run,is⟩ := key_run e
    have insert := std.collections.hash.set.HashSet.insert.spec core.cmp.EqU64 ⟨seen⟩ w fun y => by
      simp [core.cmp.EqU64,core.cmp.PartialEqU64]
    have call : core.ops.function.FnMut.call_mut sort_entries.closure.Insts.CoreOpsFunctionFnMutTupleShared3UnwindEntryBool ⟨seen⟩ e =
        ok (decide (w ∉ seen),(if w ∈ seen then ⟨seen⟩ else ⟨w :: seen⟩ : std.collections.hash.set.HashSet Std.U64)) := by
      change core.ops.function.FnMut.dropBack _ _ _ = _
      simp only [core.ops.function.FnMut.dropBack,sort_entries.closure.Insts.CoreOpsFunctionFnMutTupleShared3UnwindEntryBool.call_mut,
        run,step_eq,bind_ok,insert]
      simp only [uncurry,step_eq,bind_ok]
      congr!
    have mem : ∀ k, k ∈ seen.map (·.val) ↔ ∃ v ∈ seen, v.val = k := fun k => List.mem_map
    by_cases old : w ∈ seen
    · obtain ⟨l,rest,sub,leads⟩ := retained es seen
      refine ⟨l,?_,sub.cons _,fun k => ?_⟩
      · rw [alloc.vec.retainList]; refine (Straight.pass call _).trans ?_; simp [old,rest]
      · rw [leads k]
        split
        · rfl
        · next new =>
          rw [List.find?_cons_of_neg]
          simp only [decide_eq_true_eq]
          rintro rfl
          exact new ((mem _).mpr ⟨w,old,is⟩)
    · obtain ⟨l,rest,sub,leads⟩ := retained es (w :: seen)
      refine ⟨e :: l,?_,sub.cons_cons _,fun k => ?_⟩
      · rw [alloc.vec.retainList]; refine (Straight.pass call _).trans ?_; simp [old,rest]
      · by_cases here : key e = k
        · subst here
          rw [List.find?_cons_of_pos (by simp),List.find?_cons_of_pos (by simp),ite_eq_right]
          rw [mem]; rintro ⟨v,hv,e⟩
          exact old (UScalar.eq_of_val_eq (e.trans is.symm) ▸ hv)
        · rw [List.find?_cons_of_neg (by simpa using here),List.find?_cons_of_neg (by simpa using here),leads k]
          have : k ∈ (w :: seen).map (·.val) ↔ k ∈ seen.map (·.val) := by
            simp only [List.map_cons,List.mem_cons,is]
            exact ⟨fun h => h.resolve_left fun e => here e.symm,.inr⟩
          simp only [this]

/-- The sample decides only whether to drop entries before the sort. -/
theorem sampled (es : Slice Item) (long : 1024 ≤ es.val.length) : ∃ b, mostly_repeats es = ok b := by
  have value : SAMPLE = 256#usize := by simp [SAMPLE]
  obtain ⟨step,div,is⟩ := UScalar.div_spec es.len (y := SAMPLE) (by rw [value]; decide)
  have is : step.val = es.val.length/256 := by rw [is,value]; rfl
  have top : es.val.length ≤ Std.Usize.max := es.property
  have rounds : ∀ n (iter : core.ops.range.Range Std.Usize) (seen : List Std.U64) (at_ : Std.Usize), iter.end.val = 256 → iter.start.val ≤ 256 →
      256-iter.start.val = n → at_.val = iter.start.val*step.val → seen.length ≤ iter.start.val →
      ∃ s : List Std.U64, mostly_repeats_loop iter es step ⟨seen⟩ at_ = ok ⟨s⟩ ∧ s.length ≤ 256 := by
    intro n
    induction n with
    | zero =>
      intro iter seen at_ last le left _ short
      refine ⟨seen,LoopRounds.last ?_,by omega⟩
      have := LoopRounds.noNumber iter.start iter.end (by omega)
      simp only [mostly_repeats_loop.body,this,step_eq,bind_ok]
      rfl
    | succ n ih =>
      intro iter seen at_ last le left here short
      obtain ⟨next,isn,run⟩ := LoopRounds.number iter.start iter.end (by omega)
      have small : iter.start.val*step.val ≤ 255*step.val := Nat.mul_le_mul_right _ (by omega)
      have inside : at_.val < es.val.length := by omega
      obtain ⟨w,keyed,_⟩ := key_run es.val[at_.val]
      have insert := std.collections.hash.set.HashSet.insert.spec core.cmp.EqU64 ⟨seen⟩ w fun y => by
        simp [core.cmp.EqU64,core.cmp.PartialEqU64]
      obtain ⟨at',add,wrap,isa⟩ := Straight.plusSize at_ step (by omega)
      have index : Slice.index_usize es at_ = ok es.val[at_.val] := by simp [Slice.index_usize,inside]
      obtain ⟨s,rest,few⟩ := ih ⟨next,iter.end⟩ (if w ∈ seen then seen else w :: seen) at' last (by dsimp only; omega) (by dsimp only; omega)
        (by dsimp only; rw [isa,here,isn,Nat.succ_mul]) (by dsimp only; split <;> simp only [List.length_cons,isn] <;> omega)
      refine ⟨s,(LoopRounds.more ?_).trans rest,few⟩
      simp only [mostly_repeats_loop.body,run,step_eq,bind_ok,index,keyed,insert,add,wrap,lift]
      split <;> rfl
  obtain ⟨s,run,few⟩ := rounds 256 ⟨0#usize,SAMPLE⟩ [] 0#usize (by rw [value]; rfl) (by simp) (by simp) (by simp) (by simp)
  have len : std.collections.hash.set.HashSet.len (⟨s⟩ : std.collections.hash.set.HashSet Std.U64) =
      ok (Usize.ofNatCore s.length (by scalar_tac)) := by
    have : s.length ≤ Std.Usize.max := by scalar_tac
    simp [std.collections.hash.set.HashSet.len,this]
  unfold mostly_repeats
  simp only [div,step_eq,bind_ok,std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default,run,len]
  obtain ⟨q,hq,isq⟩ := UScalar.div_spec SAMPLE (y := 4#usize) (by decide)
  obtain ⟨r,mul,wrap,_⟩ := Straight.timesSize q 3#usize (by rw [isq,value]; scalar_tac)
  exact ⟨_,by simp only [hq,step_eq,bind_ok,mul,wrap,lift]; rfl⟩

theorem sorted_run (par : bald_par.Par) (es : alloc.vec.Vec Item) : ∃ l, sort_entries par es = ok l ∧ Sorted es.val l.val := by
  -- What is left before the sort.
  have before : ∃ m : alloc.vec.Vec Item, (if es.len ≥ 1024#usize then do
        let b ← mostly_repeats es.deref
        if b then do
          let seen ← std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default Std.U64 rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault
          alloc.vec.Vec.retain sort_entries.closure.Insts.CoreOpsFunctionFnMutTupleShared3UnwindEntryBool es seen
        else ok es
      else ok es) = ok m ∧ m.val.length ≤ es.val.length ∧ (∀ e ∈ m.val, e ∈ es.val) ∧ ∀ k, m.val.find? (key · = k) = es.val.find? (key · = k) := by
    by_cases long : es.len ≥ 1024#usize
    · obtain ⟨b,sample⟩ := sampled es.deref (by simpa [alloc.vec.Vec.deref] using long)
      simp only [long,ite_true,sample,step_eq,bind_ok]
      cases b with
      | false => exact ⟨es,rfl,Nat.le_refl _,fun _ h => h,fun _ => rfl⟩
      | true =>
        obtain ⟨l,run,sub,leads⟩ := retained es.val []
        have fits : l.length ≤ Std.Usize.max := Nat.le_trans sub.length_le es.property
        refine ⟨.from l fits,?_,by simpa using sub.length_le,fun e h => sub.subset (by simpa using h),fun k => by simpa using leads k⟩
        simp only [ite_true,std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default,step_eq,bind_ok,alloc.vec.Vec.retain,run]
        exact dite_eq_left fits
    · exact ⟨es,by simp only [long,ite_false],Nat.le_refl _,fun _ h => h,fun _ => rfl⟩
  obtain ⟨m,run,few,sub,leads⟩ := before
  obtain ⟨out,sort,is⟩ := ParLaws.stable_ok (s := m.slice) (ParLaws.order_nat key
    (cmp := bald_par.sort.keyed core.cmp.OrdU64 P.Insts.CoreOpsFunctionFnTupleShared0UnwindEntryU64 entry_key) fun a _ b _ => by
      obtain ⟨x,ra,ia⟩ := key_run a
      obtain ⟨y,rb,ib⟩ := key_run b
      simp only [bald_par.sort.keyed,P.Insts.CoreOpsFunctionFnTupleShared0UnwindEntryU64,
        P.Insts.CoreOpsFunctionFnTupleShared0UnwindEntryU64.call,ra,rb,step_eq,bind_ok,core.cmp.OrdU64]
      rw [← ia,← ib])
  have is : out.val = m.val.mergeSort fun a b => decide (key a ≤ key b) := is.trans (by
    congr 1; funext a b; rw [← decide_not]; exact decide_eq_decide.mpr Nat.not_lt)
  have s := stable m.val
  rw [← is] at s
  refine ⟨⟨out⟩,?_,Nat.le_trans s.few few,s.ordered,fun e h => sub e (s.from_ e h),fun k => (s.leads k).trans (leads k)⟩
  unfold sort_entries
  refine (Straight.pass run _).trans ?_
  simp only [alloc.vec.Vec.deref_mut,lift,step_eq,bind_ok]
  exact Straight.pass sort _

#print axioms sorted_run
end UnwindSort
