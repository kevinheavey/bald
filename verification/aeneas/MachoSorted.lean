import MachoGrown
import Mathlib.Order.Prod.Lex.Basic

/-! `order` in `bald-macho-layout` puts every section into a list, each once. -/
open Aeneas Aeneas.Std Result bald_macho_layout
open LoopInverse (step got)
open core.iter.traits.iterator
namespace MachoSorted
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- What sections are sorted by. -/
abbrev Key := Std.U32 × Std.U32 × Std.U32 × Std.Usize × Std.U8
abbrev Rank := ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ
def rank (k : Key) : Rank := toLex (k.1.val,toLex (k.2.1.val,toLex (k.2.2.1.val,toLex (k.2.2.2.1.val,k.2.2.2.2.val))))

abbrev ord := TupleWVUT.Insts.CoreCmpOrd core.cmp.OrdU32 core.cmp.OrdU32 core.cmp.OrdU32 (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdU8)

theorem two {a b : ℕ} {o : Result Ordering} {α : Type} [LinearOrder α] {x y : α} (next : ∃ p, o = ok p ∧ (p = .lt ↔ x < y)) :
    ∃ p, (if compare a b = .eq then o else ok (compare a b)) = ok p ∧ (p = .lt ↔ (toLex (a,x) : ℕ ×ₗ α) < toLex (b,y)) := by
  rw [Prod.Lex.toLex_lt_toLex]
  rcases Nat.lt_trichotomy a b with h | rfl | h
  · rw [Nat.compare_eq_lt.mpr h]; exact ⟨_,rfl,by simp [h]⟩
  · obtain ⟨p,p_,is⟩ := next
    rw [ite_eq_left (Nat.compare_eq_eq.mpr rfl)]
    exact ⟨p,p_,by simp [is]⟩
  · rw [Nat.compare_eq_gt.mpr h]; exact ⟨_,rfl,by simp; omega⟩

theorem compares (x y : Key) : ∃ o, ord.cmp x y = ok o ∧ (o = .lt ↔ rank x < rank y) := by
  obtain ⟨a,b,c,d,e⟩ := x
  obtain ⟨a',b',c',d',e'⟩ := y
  have last : ∃ p, core.tuple.OrdPair.cmp core.cmp.OrdUsize core.cmp.OrdU8 (d,e) (d',e') = ok p ∧ (p = .lt ↔ (toLex (d.val,e.val) : ℕ ×ₗ ℕ) < toLex (d'.val,e'.val)) := by
    obtain ⟨p,p_,is⟩ := two (a := d.val) (b := d'.val) (o := ok (compare e.val e'.val)) (x := e.val) (y := e'.val) ⟨_,rfl,Nat.compare_eq_lt⟩
    refine ⟨p,p_ ▸ ?_,is⟩
    unfold core.tuple.OrdPair.cmp
    have one : liftFun2 core.cmp.impls.OrdUsize.cmp d d' = ok (compare d.val d'.val) := rfl
    have two_ : liftFun2 core.cmp.impls.OrdU8.cmp e e' = ok (compare e.val e'.val) := rfl
    simp only [one,two_,bind_ok]
    generalize compare d.val d'.val = q
    cases q <;> simp
  obtain ⟨p,p_,is⟩ := two (a := a.val) (b := a'.val) (two (a := b.val) (b := b'.val) (two (a := c.val) (b := c'.val) last))
  refine ⟨p,p_ ▸ ?_,is⟩
  have h1 : core.cmp.OrdU32.cmp a a' = ok (compare a.val a'.val) := rfl
  have h2 : core.cmp.OrdU32.cmp b b' = ok (compare b.val b'.val) := rfl
  have h3 : core.cmp.OrdU32.cmp c c' = ok (compare c.val c'.val) := rfl
  show TupleWVUT.Insts.CoreCmpOrd.cmp _ _ _ _ _ _ = _
  unfold TupleWVUT.Insts.CoreCmpOrd.cmp
  simp only [h1,h2,h3,bind_ok]

/-- Names fit into memory. -/
def Short (secs : List bald_macho_core.OutSec) : Prop := ∀ s ∈ secs, (MachoGroups.bytes s.segname).length ≤ Std.Usize.max

abbrev by_ := order.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4OutputSectionIdTupleU32U32U32PairUsizeU8

theorem key_ok {secs : Slice bald_macho_core.OutSec} (short : Short secs.val) {b o} {i : bald_macho_ids.OutputSectionId} (inside : i.val < secs.val.length) :
    ∃ k : Key, order.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4OutputSectionIdTupleU32U32U32PairUsizeU8.call_mut (secs,b,o) i = ok (k,(secs,b,o)) := by
  obtain ⟨s,s1,s2⟩ := Straight.result (Slice.index_usize_spec secs (UScalar.cast .Usize i) (by rw [MachoGroups.wide]; exact inside))
  have m : s ∈ secs.val := by rw [s2]; exact List.getElem_mem _
  obtain ⟨t,t_⟩ : ∃ t, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref s.segname = ok t := ⟨_,dite_eq_left (short s m)⟩
  obtain ⟨r,r_⟩ := MachoGroups.rank_ok t
  unfold order.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4OutputSectionIdTupleU32U32U32PairUsizeU8.call_mut
  obtain ⟨z,z_⟩ : ∃ z, is_thread_data s = ok z := by
    unfold is_thread_data
    simp only [lift,bind_ok]
    split <;> exact ⟨_,rfl⟩
  simp only [uncurry,bald_macho_ids.OutputSectionId.index,lift,bind_ok,s1,t_,r_,z_]
  obtain ⟨g,g_⟩ : ∃ g, (if (s.flags &&& bald_macho_types.S_ATTR_PURE_INSTRUCTIONS != 0#u32) = true then ok 0#u32
      else if z = true then ok 2#u32 else if s.zerofill = true then ok 3#u32 else ok 1#u32 : Result Std.U32) = ok g := by
    split
    · exact ⟨_,rfl⟩
    split
    · exact ⟨_,rfl⟩
    split <;> exact ⟨_,rfl⟩
  simp only [g_,bind_ok]
  unfold alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq alloc.string.String.Insts.CoreCmpPartialEqStr.eq
  simp only [bind_ok]
  split
  · split <;> exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩

abbrev F := order.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4OutputSectionIdTupleU32U32U32PairUsizeU8.call_mut

/-- What sorting by these keys gives. -/
theorem sort_keys {secs : Slice bald_macho_core.OutSec} {b o} {s : Slice bald_macho_ids.OutputSectionId} (key : bald_macho_ids.OutputSectionId → Rank)
    (known : ∀ i ∈ s.val, ∃ k : Key, F (secs,b,o) i = ok (k,(secs,b,o)) ∧ key i = rank k) :
    ∃ t, alloc.slice.Slice.sort_by_key by_ ord s (secs,b,o) = ok t ∧ t.val.Perm s.val ∧ t.val.Pairwise fun x y => key x ≤ key y := by
  have order_ : bald_par.sort.Order (fun x y => do
      let (a,_) ← F (secs,b,o) x
      let (c,_) ← F (secs,b,o) y
      ord.cmp a c) s.val (fun x y => decide (key x < key y)) := by
    refine ⟨fun x hx y hy => ?_,fun x hx y hy h => ?_,fun x hx y hy z hz h h' => ?_⟩
    · obtain ⟨a,a_,ka⟩ := known x hx
      obtain ⟨c,c_,kc⟩ := known y hy
      obtain ⟨p,p_,is⟩ := compares a c
      exact ⟨p,by beta_reduce; rw [a_,c_]; exact (bind_ok _ _).trans ((bind_ok _ _).trans p_),by simp only [ka,kc,decide_eq_true_iff]; exact is⟩
    · simp only [decide_eq_true_iff,decide_eq_false_iff_not] at *; exact not_lt.mpr h.le
    · simp only [decide_eq_false_iff_not,not_lt] at *; exact h.trans h'
  obtain ⟨out,made,out_⟩ := ParLaws.stable_ok order_
  refine ⟨out,made,by rw [out_]; exact List.mergeSort_perm ..,?_⟩
  rw [out_]
  refine (List.pairwise_mergeSort ?_ ?_ _).imp ?_
  · intro x y z h h'; simp only [Bool.not_eq_true',decide_eq_false_iff_not,not_lt] at *; exact h.trans h'
  · intro x y; simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,not_lt]; exact le_total _ _
  · intro x y h; simpa using h

/-- Sorting keeps the sections. -/
theorem sort_is {secs : Slice bald_macho_core.OutSec} (short : Short secs.val) {b o} {s t : Slice bald_macho_ids.OutputSectionId} (inside : ∀ i ∈ s.val, i.val < secs.val.length)
    (run : alloc.slice.Slice.sort_by_key by_ ord s (secs,b,o) = ok t) : t.val.Perm s.val := by
  have known : ∃ key : bald_macho_ids.OutputSectionId → Rank, ∀ i ∈ s.val, ∃ k : Key, order.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4OutputSectionIdTupleU32U32U32PairUsizeU8.call_mut (secs,b,o) i = ok (k,(secs,b,o)) ∧ key i = rank k := by
    classical
    refine ⟨fun i => if h : i.val < secs.val.length then rank (key_ok (b := b) (o := o) short h).choose else toLex (0,toLex (0,toLex (0,toLex (0,0)))),fun i m => ?_⟩
    exact ⟨_,(key_ok short (inside i m)).choose_spec,dite_eq_left (inside i m)⟩
  obtain ⟨key,known⟩ := known
  obtain ⟨out,made,perm,_⟩ := sort_keys key known
  obtain rfl := got (made.symm.trans run)
  exact perm

/-- **The order has every section, each once.** -/
theorem order_is {secs : Slice bald_macho_core.OutSec} (short : Short secs.val) (few : secs.val.length < 2^32) {b v} (run : order secs b = ok v) :
    (v.val.map (·.val)).Perm (List.range secs.val.length) := by
  unfold order at run
  obtain ⟨_,_,run1⟩ := step run
  obtain ⟨o,_,run2⟩ := step run1
  obtain ⟨m,m_,run3⟩ := step run2
  obtain rfl := got m_
  obtain ⟨w,w_,run4⟩ := step run3
  obtain ⟨⟨s,back⟩,lent,run5⟩ := step run4
  obtain ⟨m1,m2⟩ := MachoGroups.lent lent
  obtain ⟨t,t_,run6⟩ := step run5
  obtain rfl := got run6
  obtain ⟨xs,yields,xs_⟩ := Iterator.Yields.range 0#usize (Slice.len secs)
  have xs_ : xs.map UScalar.val = List.range secs.val.length := by rw [xs_,List.range_eq_range']; simp
  have number : ∀ i ∈ xs, P.Insts.CoreOpsFunctionFnMutTupleUsizeOutputSectionId.call_mut bald_macho_ids.OutputSectionId.from_usize_unchecked i =
      ok (UScalar.cast .U32 i,bald_macho_ids.OutputSectionId.from_usize_unchecked) ∧ (UScalar.cast .U32 i).val = i.val := by
    intro i m
    have less : i.val < secs.val.length := by
      have : i.val ∈ xs.map UScalar.val := List.mem_map_of_mem m
      rw [xs_] at this; exact List.mem_range.mp this
    have small : i.val < 2^32 := by omega
    refine ⟨?_,by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt small⟩
    show bald_macho_ids.OutputSectionId.from_usize_unchecked i >>= _ = _
    have made : bald_macho_ids.OutputSectionId.from_usize_unchecked i = ok (UScalar.cast .U32 i) := by
      unfold bald_macho_ids.OutputSectionId.from_usize_unchecked
      first
      | rfl
      | have fits : i ≤ UScalar.cast .Usize core.num.U32.MAX := by
          show i.val ≤ (UScalar.cast .Usize core.num.U32.MAX : Std.Usize).val
          have : (UScalar.cast .Usize core.num.U32.MAX : Std.Usize).val = 2^32-1 := by
            rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits,core.num.U32.MAX] <;> decide)
          omega
        simp only [lift,bind_ok,massert,fits,ite_true]
    rw [made]; exact bind_ok _ _
  obtain ⟨u,u_,vals⟩ := (yields.map P.Insts.CoreOpsFunctionFnMutTupleUsizeOutputSectionId bald_macho_ids.OutputSectionId.from_usize_unchecked (fun i => UScalar.cast .U32 i)
    fun i m => (number i m).1).collect (by rw [List.length_map]; have := congrArg List.length xs_; simp at this; rw [this]; exact secs.property)
  obtain rfl := got (u_.symm.trans w_)
  have all : (u.val.map fun i : bald_macho_ids.OutputSectionId => i.val) = List.range secs.val.length := by
    rw [vals,List.map_map,← xs_]
    exact List.map_congr_left fun i m => (number i m).2
  have perm := sort_is short (by
    rw [m1]; intro i m
    have : i.val ∈ u.val.map fun i : bald_macho_ids.OutputSectionId => i.val := List.mem_map_of_mem m
    rw [all] at this; exact List.mem_range.mp this) t_
  rw [m2,← all,← m1]
  exact perm.map _

#print axioms order_is
end MachoSorted
