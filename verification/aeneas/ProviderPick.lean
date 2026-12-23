import ResolveExtractWorklist
import LeastKey
import ScanReach

/-! The archive member that a reference loads. If several archives provide
the name, it is the one that GNU ld's scan reaches first from the file
with the reference. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_worklist
open bald_resolve_extract_worklist.bald_resolve_lazy_table
open bald_resolve_extract_worklist.bald_resolve_lazy_providers
namespace ProviderPick
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- The input number of a member. It is stored with one added. -/
def number (m : MemberIndex) : Nat := m.inner.val.val - 1

theorem number_inj {a b : MemberIndex} (h : number a = number b) : a = b := by
  obtain ⟨⟨x,hx⟩⟩ := a
  obtain ⟨⟨y,hy⟩⟩ := b
  have hx' : x.val ≠ 0 := fun e => hx (by scalar_tac)
  have hy' : y.val ≠ 0 := fun e => hy (by scalar_tac)
  simp only [number] at h
  have : x = y := (UScalar.eq_equiv _ _).mpr (by omega)
  subst this
  rfl

theorem index_exact (m : MemberIndex) : ∃ u, m.index = ok u ∧ u.val = number m := by
  obtain ⟨⟨x,hx⟩⟩ := m
  have pos : 1 ≤ x.val := by
    rcases Nat.eq_zero_or_pos x.val with h | h
    · exact (hx (by scalar_tac)).elim
    · exact h
  obtain ⟨y,sub,wrap,ey⟩ := Straight.minus32 x 1#u32 pos
  refine ⟨UScalar.cast .Usize y,?_,?_⟩
  · unfold MemberIndex.index
    simp only [core.num.nonzero.NonZero.get,bind_ok]
    first | exact Straight.pass sub _ | exact Straight.pass (congrArg ok wrap) _
  · rw [Std.U32.cast_Usize_val_eq]
    simp only [number]
    have : (1#u32).val = 1 := rfl
    omega

/-- The same order as in the translation of its own crate. -/
def scan (o : bald_resolve_extract_worklist.bald_resolve_scan_order.ScanOrder) : _root_.bald_resolve_scan_order.ScanOrder :=
  ⟨o.rank,o.read_until,o.explicit_groups,o.start,o.lld,o.keeps_commons,o.skip_backward,o.skip_backward_from_dsos⟩

theorem key_same (o : bald_resolve_extract_worklist.bald_resolve_scan_order.ScanOrder) (i r : Std.Usize) :
    o.key i r = (scan o).key i r := rfl

/-- `m` comes before `n` on the way from input `r`. -/
def Sooner (t : LazyTable) (r m n : Nat) : Prop := ScanReach.Before (ScanReach.visits (scan t.order) r) m n

/-- The table of a GNU link that has read this many inputs. -/
structure Ready (t : LazyTable) (inputs : Nat) : Prop where
  gnu : t.order.lld = false
  ranks : t.order.rank.val.length = inputs
  starts : t.order.start.val.length = inputs

/-- The providers of a name, if several archives have one. -/
def row (t : LazyTable) (key : Nat) : Option (Slice Provider) :=
  (t.providers.entries.find? fun e => decide (key = e.1.val)).map Prod.snd

/-- The number that names the entry in the table. -/
def label (e : EntryRef) : Nat := e.ordinal.inner.val.val / 4

theorem key_exact (e : EntryRef) : ∃ k, e.key = ok k ∧ k.val = label e := by
  obtain ⟨⟨⟨x,hx⟩⟩,u⟩ := e
  refine ⟨⟨x.bv >>> 2⟩,?_,?_⟩
  · unfold EntryRef.key bald_resolve_lazy_buffers.NameOrdinal.key
    simp only [core.num.nonzero.NonZero.get,bind_ok]
    have wide : 2 < UScalarTy.Usize.numBits := by
      rw [UScalarTy.Usize_numBits_eq]
      rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
    first
    | exact Straight.shr x 2#i32 ⟨by decide,wide⟩
    | refine congrArg ok ((UScalar.eq_equiv_bv_eq _ _).mpr ?_)
      exact congrArg x.bv.ushiftRight (Nat.mod_eq_of_lt wide)
  · change (x.bv >>> 2).toNat = x.val / 4
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    rfl

theorem lookup_exact (t : LazyTable) (k : Std.Usize) :
    std.collections.hash.map.HashMap.get (core.borrow.Borrow.Blanket Std.Usize) core.cmp.EqUsize t.providers k =
      ok (row t k.val) := by
  rw [std.collections.hash.map.HashMap.get.spec (core.borrow.Borrow.Blanket Std.Usize) core.cmp.EqUsize t.providers k
    id (fun _ _ => rfl) (fun x => rfl)]
  unfold row
  congr 3
  funext e
  exact decide_eq_decide.mpr (UScalar.eq_equiv k e.1)

theorem pair_cmp (p q : Std.U8 × Std.Usize) : ∃ c, core.tuple.OrdPair.cmp core.cmp.OrdU8 core.cmp.OrdUsize p q = ok c ∧
    (c = .gt ↔ q.1.val < p.1.val ∨ (q.1.val = p.1.val ∧ q.2.val < p.2.val)) := by
  have one : core.cmp.impls.OrdU8.cmp p.1 q.1 = compare p.1.val q.1.val := rfl
  have two : core.cmp.impls.OrdUsize.cmp p.2 q.2 = compare p.2.val q.2.val := rfl
  simp only [core.tuple.OrdPair.cmp,liftFun2,one,two]
  rcases Nat.lt_trichotomy p.1.val q.1.val with h | h | h
  · rw [Nat.compare_eq_lt.mpr h]
    exact ⟨.lt,Straight.pass rfl _,iff_of_false (by decide) (by omega)⟩
  · rw [Nat.compare_eq_eq.mpr h]
    refine ⟨compare p.2.val q.2.val,Straight.pass rfl _,?_⟩
    rw [Nat.compare_eq_gt]
    omega
  · rw [Nat.compare_eq_gt.mpr h]
    exact ⟨.gt,Straight.pass rfl _,iff_of_true rfl (by omega)⟩

/-- The least key among the members that `choose` takes from a row. -/
theorem among_exact {T : Type} (inst : core.ops.function.Fn T Provider (Option MemberIndex)) (f : T)
    (choose : Provider → Option MemberIndex) {t : LazyTable} {inputs : Nat} (ready : Ready t inputs) (e : EntryRef)
    (r : Std.Usize) (hr : r.val < inputs) {ps : Slice Provider} (found : row t (label e) = some ps)
    (pure_ : ∀ p ∈ ps.val, inst.FnMutInst.call_mut f p = ok (choose p,f))
    (inside : ∀ p ∈ ps.val, ∀ m, choose p = some m → number m < inputs) :
    ∃ res, LazyTable.pick_among inst t e r f = ok res ∧
      match res with
      | none => ∀ p ∈ ps.val, choose p = none
      | some m => (∃ p ∈ ps.val, choose p = some m) ∧
          ∀ p ∈ ps.val, ∀ n, choose p = some n → n = m ∨ Sooner t r.val (number m) (number n) := by
  have size : ScanReach.Sized (scan t.order) := ⟨ready.starts.trans ready.ranks.symm⟩
  let xs := ps.val.filterMap choose
  have within : ∀ m ∈ xs, number m < (scan t.order).rank.val.length := by
    intro m hm
    obtain ⟨p,hp,e⟩ := List.mem_filterMap.mp hm
    exact ready.ranks ▸ inside p hp m e
  have valued : ∀ m ∈ xs, ∃ c : Std.U8 × Std.Usize,
      LazyTable.pick_among.closure.Insts.CoreOpsFunctionFnMutTupleShared4MemberIndexPairU8Usize.call_mut inst (t,r) m = ok (c,(t,r)) ∧
      c.1.val = ScanReach.group (scan t.order) (number m) r.val ∧ c.2.val = number m := by
    intro m hm
    obtain ⟨u,run,eu⟩ := index_exact m
    obtain ⟨c,key,ec⟩ := ScanReach.key_value (scan t.order) size ready.gnu u r (eu ▸ within m hm) (by
      show _ < t.order.rank.val.length; rw [ready.ranks]; exact hr)
    refine ⟨(c,u),?_,eu ▸ ec,eu⟩
    refine (Straight.pass run _).trans ?_
    rw [key_same]
    exact Straight.pass key _
  classical
  let value : MemberIndex → Std.U8 × Std.Usize := fun m => if h : m ∈ xs then (valued m h).choose else (0#u8,0#usize)
  have value_ : ∀ m (h : m ∈ xs), LazyTable.pick_among.closure.Insts.CoreOpsFunctionFnMutTupleShared4MemberIndexPairU8Usize.call_mut inst (t,r) m = ok (value m,(t,r)) ∧
      (value m).1.val = ScanReach.group (scan t.order) (number m) r.val ∧ (value m).2.val = number m := by
    intro m h
    simp only [value,h,_root_.dite_true]
    exact (valued m h).choose_spec
  have read := LeastKey.filterMap (core.iter.traits.iterator.IteratorSliceIter Provider) inst.FnMutInst f choose
    (IteratorStream.slice ps) pure_
  obtain ⟨res,run,best⟩ := LeastKey.least _ (Pair.Insts.CoreCmpOrd core.cmp.OrdU8 core.cmp.OrdUsize)
    (LazyTable.pick_among.closure.Insts.CoreOpsFunctionFnMutTupleShared4MemberIndexPairU8Usize inst) (t,r) value
    (fun a b => ScanReach.Less (scan t.order) r.val (number a) (number b))
    (by unfold ScanReach.Less; intros; omega) (by unfold ScanReach.Less; intros; omega) (by unfold ScanReach.Less; intros; omega)
    read (fun m h => (value_ m h).1) (by
      intro a ha b hb
      obtain ⟨_,a1,a2⟩ := value_ a ha
      obtain ⟨_,b1,b2⟩ := value_ b hb
      obtain ⟨c,run,gt⟩ := pair_cmp (value a) (value b)
      refine ⟨c,run,gt.trans ?_⟩
      unfold ScanReach.Less
      rw [a1,a2,b1,b2])
  refine ⟨res,?_,?_⟩
  · obtain ⟨k,first,ek⟩ := key_exact e
    unfold LazyTable.pick_among
    refine (Straight.pass first _).trans ((Straight.pass (lookup_exact t k) _).trans ?_)
    rw [ek,found]
    refine (Straight.pass (x := core.ops.control_flow.ControlFlow.Continue ps) rfl _).trans ?_
    refine (Straight.pass (show core.slice.Slice.iter ps = ok ⟨ps,0⟩ from rfl) _).trans ?_
    refine (Straight.pass (show core.iter.traits.iterator.Iterator.filter_map.default _ inst.FnMutInst
      (⟨ps,0⟩ : core.slice.iter.Iter Provider) f = ok ⟨⟨ps,0⟩,f⟩ from rfl) _).trans ?_
    exact run
  · cases res with
    | none =>
      intro p hp
      exact List.filterMap_eq_nil_iff.mp best p hp
    | some m =>
      refine ⟨List.mem_filterMap.mp best.1,fun p hp n en => ?_⟩
      have hn : n ∈ xs := List.mem_filterMap.mpr ⟨p,hp,en⟩
      have no := best.2 n hn
      by_cases same : number n = number m
      · exact .inl (number_inj same)
      · refine .inr ((ScanReach.less_before _ _ _ _ (within m best.1) (within n hn)).mp ?_)
        unfold ScanReach.Less at no ⊢
        omega

/-! ## The two choices -/

/-- Whether several members provide the name. -/
def several (e : EntryRef) : Bool := e.ordinal.inner.val.val % 2 = 1

theorem multi_exact (e : EntryRef) : e.multi = ok (several e) := by
  obtain ⟨⟨⟨x,hx⟩⟩,u⟩ := e
  unfold EntryRef.multi bald_resolve_lazy_buffers.NameOrdinal.multi several
  simp only [core.num.nonzero.NonZero.get,bind_ok,lift]
  have value : (x &&& 1#usize).val = x.val % 2 := by
    rw [UScalar.val_and]
    exact Nat.and_one_is_mod _
  have : (x &&& 1#usize) = 0#usize ↔ ¬x.val % 2 = 1 := by
    rw [UScalar.eq_equiv,value]
    change _ = 0 ↔ _
    omega
  congr 1
  by_cases h : x.val % 2 = 1 <;> simp [bne,this,h]

/-- What the table stores for each name. -/
def stored (t : LazyTable) (e : EntryRef) : Option Metadata := (t.slots.metadata.val[label e - 1]?).join

theorem stored_exact {t : LazyTable} {e : EntryRef} {m : Metadata} (h : stored t e = some m) (some_ : 0 < label e) :
    ∃ i, e.ordinal.index = ok i ∧
      bald_resolve_lazy_buffers.Slots.impl.metadata Metadata.Insts.CoreMarkerCopy t.slots i = ok m := by
  obtain ⟨k,first,ek⟩ := key_exact e
  obtain ⟨i,sub,wrap,ei⟩ := Straight.minusSize k 1#usize (by rw [ek]; exact some_)
  have ei : i.val = label e - 1 := by rw [← ek]; exact ei
  refine ⟨i,?_,?_⟩
  · first | exact (Straight.pass first _).trans sub | exact (Straight.pass first _).trans (congrArg ok wrap)
  · unfold stored at h
    rw [← ei] at h
    have here : t.slots.metadata.val[i.val]? = some (some m) := by
      cases e : t.slots.metadata.val[i.val]? with
      | none => rw [e] at h; cases h
      | some o => rw [e] at h; exact congrArg some h
    obtain ⟨lt,at_⟩ := List.getElem?_eq_some_iff.mp here
    obtain ⟨x,run,ex⟩ := Straight.result (alloc.vec.Vec.index_usize_spec t.slots.metadata i lt)
    rw [at_] at ex
    subst ex
    exact (Straight.pass run _).trans (Straight.pass (x := some m) rfl _)

/-- A name with one provider loads that one. -/
theorem pick_only {t : LazyTable} {e : EntryRef} {m : Metadata} (h : stored t e = some m) (some_ : 0 < label e)
    (one : several e = false) (r : Std.Usize) :
    t.pick e r = ok m.any_member ∧ t.pick_strong e r = ok m.real_member := by
  obtain ⟨i,first,second⟩ := stored_exact h some_
  constructor
  · unfold LazyTable.pick
    refine (Straight.pass (multi_exact e) _).trans ?_
    rw [one]
    exact (Straight.pass first _).trans (Straight.pass second _)
  · unfold LazyTable.pick_strong
    refine (Straight.pass (multi_exact e) _).trans ?_
    rw [one]
    exact (Straight.pass first _).trans (Straight.pass second _)

/-- Of several providers the scan's first one is loaded. No default
version of the name (`foo@@V`) is involved. -/
theorem pick_first {t : LazyTable} {inputs : Nat} (ready : Ready t inputs) (plain : t.default_guards.entries = [])
    {e : EntryRef} {meta_ : Metadata} (h : stored t e = some meta_) (some_ : 0 < label e) (many : several e = true)
    (r : Std.Usize) (hr : r.val < inputs) {ps : Slice Provider} (found : row t (label e) = some ps) (any : ps.val ≠ [])
    (inside : ∀ p ∈ ps.val, number p.member < inputs) :
    ∃ m, t.pick e r = ok m ∧ (∃ p ∈ ps.val, p.member = m) ∧
      ∀ p ∈ ps.val, p.member = m ∨ Sooner t r.val (number m) (number p.member) := by
  have free : ∀ p ∈ ps.val, LazyTable.pick.closure.Insts.CoreOpsFunctionFnTupleShared5ProviderOptionMemberIndex.FnMutInst.call_mut
      (t,e) p = ok (some p.member,(t,e)) := by
    intro p _
    obtain ⟨u,run,_⟩ := index_exact p.member
    have open_ : LazyTable.default_blocked t e u = ok false := by
      unfold LazyTable.default_blocked
      refine (Straight.pass (x := true) (by simp [std.collections.hash.map.HashMap.is_empty,plain]) _).trans rfl
    refine Straight.pass (x := some p.member) ?_ _
    exact (Straight.pass run _).trans (Straight.pass open_ _)
  obtain ⟨res,run,best⟩ := among_exact _ (t,e) (fun p => some p.member) ready e r hr found free
    (fun p hp m eq => by cases eq; exact inside p hp)
  obtain ⟨i,first,second⟩ := stored_exact h some_
  cases res with
  | none =>
    obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ any
    exact (by simpa using best p hp : False).elim
  | some m =>
    refine ⟨m,?_,?_,fun p hp => (best.2 p hp _ rfl).imp id id⟩
    · unfold LazyTable.pick
      refine (Straight.pass (multi_exact e) _).trans ?_
      rw [many]
      refine (Straight.pass run _).trans ((Straight.pass (x := some m) rfl _).trans ?_)
      exact (Straight.pass first _).trans (Straight.pass second _)
    · obtain ⟨p,hp,eq⟩ := best.1
      exact ⟨p,hp,Option.some.inj eq⟩

/-- A tentative definition is upgraded by the first archive that has a
strong definition, if there is one. -/
theorem pick_upgrade {t : LazyTable} {inputs : Nat} (ready : Ready t inputs) {e : EntryRef} (many : several e = true)
    (r : Std.Usize) (hr : r.val < inputs) {ps : Slice Provider} (found : row t (label e) = some ps)
    (inside : ∀ p ∈ ps.val, ∀ m, p.strong = some m → number m < inputs) :
    ∃ res, t.pick_strong e r = ok res ∧
      match res with
      | none => ∀ p ∈ ps.val, p.strong = none
      | some m => (∃ p ∈ ps.val, p.strong = some m) ∧
          ∀ p ∈ ps.val, ∀ n, p.strong = some n → n = m ∨ Sooner t r.val (number m) (number n) := by
  obtain ⟨res,run,best⟩ := among_exact LazyTable.pick_strong.closure.Insts.CoreOpsFunctionFnTupleShared2ProviderOptionMemberIndex
    () Provider.strong ready e r hr found (fun _ _ => Straight.pass rfl _) inside
  refine ⟨res,?_,best⟩
  unfold LazyTable.pick_strong
  refine (Straight.pass (multi_exact e) _).trans ?_
  rw [many]
  exact run

#print axioms pick_only
#print axioms pick_first
#print axioms pick_upgrade
end ProviderPick
