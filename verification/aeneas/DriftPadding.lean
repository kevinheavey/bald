import Straight
import LayoutRelaxDrift

/-! Alignment padding keeps its first live bytes and erases every later one. -/
open Aeneas Aeneas.Std Result bald_layout_relax_drift
namespace DriftPadding

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Range := Std.U32 × Std.U32

/-- The bytes that no earlier deletion removed. -/
def live (rs : List Range) (i : Nat) : Bool := rs.all fun r => !(decide (r.1.val ≤ i) && decide (i < r.1.val + r.2.val))

/-- How many bytes from `a` to `b` are live. -/
def rank (rs : List Range) (a b : Nat) : Nat := (List.range' a (b - a)).countP (live rs)

def Sorted (rs : List Range) : Prop := rs.Pairwise fun a b => a.1.val + a.2.val ≤ b.1.val

theorem rank_split (rs : List Range) (a m b : Nat) (h : a ≤ m) (k : m ≤ b) : rank rs a b = rank rs a m + rank rs m b := by
  unfold rank
  rw [← List.countP_append]
  congr 1
  have : m = a + 1 * (m - a) := by omega
  rw [show List.range' m (b - m) = List.range' (a + 1 * (m - a)) (b - m) by rw [← this],List.range'_append]
  congr 1
  omega

theorem rank_all (rs : List Range) (a b : Nat) (h : ∀ i, a ≤ i → i < b → live rs i = true) : rank rs a b = b - a := by
  unfold rank
  rw [List.countP_eq_length.mpr,List.length_range']
  intro i mem
  have := List.mem_range'_1.mp mem
  exact h i this.1 (by omega)

theorem rank_none (rs : List Range) (a b : Nat) (h : ∀ i, a ≤ i → i < b → live rs i = false) : rank rs a b = 0 := by
  unfold rank
  rw [List.countP_eq_zero]
  intro i mem
  have := List.mem_range'_1.mp mem
  simp [h i this.1 (by omega)]

theorem rank_same (rs ts : List Range) (a b : Nat) (h : ∀ i, a ≤ i → i < b → live rs i = live ts i) :
    rank rs a b = rank ts a b := by
  unfold rank
  apply List.countP_congr
  intro i mem
  have := List.mem_range'_1.mp mem
  rw [h i this.1 (by omega)]

def tail (a b keep : Nat) : List (Nat × Nat) := if a + keep < b then [(a + keep,b - (a + keep))] else []

/-- The ranges that the loop emits. -/
def erased (last : Nat) : List Range → Nat → Nat → List (Nat × Nat)
  | [],at_,keep => tail at_ last keep
  | r :: rs,at_,keep =>
    if last ≤ r.1.val then tail at_ last keep
    else tail at_ r.1.val keep ++ erased last rs (max at_ (r.1.val + r.2.val)) (keep - (r.1.val - at_))

def covers (ps : List (Nat × Nat)) (i : Nat) : Prop := ∃ p ∈ ps, p.1 ≤ i ∧ i < p.1 + p.2

theorem covers_tail (a b keep i : Nat) : covers (tail a b keep) i ↔ a + keep ≤ i ∧ i < b := by
  unfold covers tail
  split
  · simp; omega
  · simp; omega

theorem covers_append (ps qs : List (Nat × Nat)) (i : Nat) : covers (ps ++ qs) i ↔ covers ps i ∨ covers qs i := by
  simp [covers,or_and_right,exists_or]

theorem live_cons (r : Range) (rs : List Range) (i : Nat) :
    live (r :: rs) i = (!(decide (r.1.val ≤ i) && decide (i < r.1.val + r.2.val)) && live rs i) := rfl

theorem live_before (rs : List Range) (i : Nat) (h : ∀ r ∈ rs, i < r.1.val) : live rs i = true := by
  rw [live,List.all_eq_true]
  intro r mem
  have := h r mem
  simp; omega

/-- The pieces are nonempty, ascending and disjoint, and stay within the padding. -/
theorem erased_shape (last : Nat) (rs : List Range) (at_ keep : Nat) :
    (∀ p ∈ erased last rs at_ keep, at_ ≤ p.1 ∧ 0 < p.2 ∧ p.1 + p.2 ≤ last) ∧
      (erased last rs at_ keep).Pairwise fun a b => a.1 + a.2 ≤ b.1 := by
  have one : ∀ a b k, (∀ p ∈ tail a b k, a ≤ p.1 ∧ 0 < p.2 ∧ p.1 + p.2 = b) ∧
      (tail a b k).Pairwise fun a b => a.1 + a.2 ≤ b.1 := by
    intro a b k
    unfold tail
    split <;> simp; omega
  induction rs generalizing at_ keep with
  | nil => exact ⟨fun p mem => by have := (one at_ last keep).1 p mem; omega,(one at_ last keep).2⟩
  | cons r rs ih =>
    rw [erased]
    split
    · exact ⟨fun p mem => by have := (one at_ last keep).1 p mem; omega,(one at_ last keep).2⟩
    · obtain ⟨inside,apart⟩ := ih (max at_ (r.1.val + r.2.val)) (keep - (r.1.val - at_))
      refine ⟨fun p mem => ?_,List.pairwise_append.mpr ⟨(one _ _ _).2,apart,fun p hp q hq => ?_⟩⟩
      · rcases List.mem_append.mp mem with mem | mem
        · have := (one _ _ _).1 p mem; omega
        · have := inside p mem; omega
      · have a := (one _ _ _).1 p hp
        have b := inside q hq
        omega

theorem erased_covers (last : Nat) (rs : List Range) (at_ keep i : Nat) (sorted : Sorted rs)
    (from_ : at_ ≤ i) (before : i < last) :
    covers (erased last rs at_ keep) i ↔ live rs i = true ∧ keep ≤ rank rs at_ i := by
  induction rs generalizing at_ keep with
  | nil =>
    rw [erased,covers_tail,rank_all [] at_ i (fun _ _ _ => rfl)]
    simp [live]; omega
  | cons r rs ih =>
    obtain ⟨head,rest⟩ := List.pairwise_cons.mp sorted
    have early : ∀ j, j < r.1.val → live (r :: rs) j = true := by
      intro j hj
      apply live_before
      intro s mem
      rcases List.mem_cons.mp mem with e | mem
      · rw [e]; exact hj
      · have := head s mem; omega
    have same : ∀ j, r.1.val + r.2.val ≤ j → live (r :: rs) j = live rs j := by
      intro j hj
      rw [live_cons]
      simp [show ¬ j < r.1.val + r.2.val by omega]
    have dead : ∀ j, r.1.val ≤ j → j < r.1.val + r.2.val → live (r :: rs) j = false := by
      intro j h k
      rw [live_cons]
      simp [h,k]
    rw [erased]
    split
    · rename_i far
      rw [covers_tail,early i (by omega),rank_all _ at_ i (fun j _ _ => early j (by omega))]
      simp; omega
    · rename_i near
      rw [covers_append,covers_tail]
      by_cases a : i < r.1.val
      · have no : ¬ covers (erased last rs (max at_ (r.1.val + r.2.val)) (keep - (r.1.val - at_))) i := by
          rintro ⟨p,mem,h,_⟩
          have := (erased_shape _ _ _ _).1 p mem; omega
        rw [early i a,rank_all _ at_ i (fun j _ _ => early j (by omega))]
        simp [no]; omega
      · by_cases b : i < r.1.val + r.2.val
        · have no : ¬ covers (erased last rs (max at_ (r.1.val + r.2.val)) (keep - (r.1.val - at_))) i := by
            rintro ⟨p,mem,h,_⟩
            have := (erased_shape _ _ _ _).1 p mem; omega
          rw [dead i (by omega) b]
          simp [no]; omega
        · rw [ih _ _ rest (by omega),same i (by omega)]
          have total : rank (r :: rs) at_ i = (r.1.val - at_) + rank rs (max at_ (r.1.val + r.2.val)) i := by
            rw [rank_split _ at_ (max at_ (r.1.val + r.2.val)) i (by omega) (by omega),
              rank_same (r :: rs) rs _ i (fun j h _ => same j (by omega))]
            congr 1
            by_cases c : at_ ≤ r.1.val
            · rw [rank_split _ at_ r.1.val _ c (by omega),rank_all _ at_ r.1.val (fun j _ _ => early j (by omega)),
                rank_none _ r.1.val _ (fun j h k => dead j h (by omega))]
              rfl
            · rw [rank_none _ at_ _ (fun j h k => dead j (by omega) (by omega))]
              omega
          rw [total]
          constructor
          · rintro (h | ⟨h,k⟩)
            · omega
            · exact ⟨h,by omega⟩
          · rintro ⟨h,k⟩
            exact .inr ⟨h,by omega⟩


/-- `retained` keeps the padding that alignment needs, or none past the skip limit. -/
theorem retained_run (position alignment skip count : Std.U64) (k : Nat) (power : alignment.val = 2 ^ k) :
    ∃ needed : Nat, needed < 2 ^ k ∧ (position.val + needed) % 2 ^ k = 0 ∧ ∃ keep : Std.U64,
      keep.val = (if skip.val ≠ 0 ∧ skip.val < needed then 0 else needed) ∧
      align.retained position alignment skip count = ok (if keep.val ≤ count.val then some keep else none) := by
  have pos : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have wide : k < 64 := by
    apply Classical.byContradiction
    intro no
    have := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.not_lt.mp no)
    have := alignment.hBounds
    scalar_tac
  obtain ⟨m,sub,wsub,vm⟩ := Straight.minus64 alignment 1#u64 (by change 1 ≤ _; omega)
  have vm' : m.val = 2 ^ k - 1 := by rw [vm,power]; rfl
  let n := UScalar.wrapping_sub 0#u64 position
  have vn : n.val = (2 ^ 64 - position.val) % 2 ^ 64 := by
    change (0#64 - position.bv).toNat = _
    rw [BitVec.toNat_sub]
    simp
  have va : (n &&& m).val = n.val % 2 ^ k := by
    rw [UScalar.val_and,vm']
    exact Nat.and_two_pow_sub_one_eq_mod _ _
  have divides : 2 ^ k ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
  have bound : position.val < 2 ^ 64 := position.bv.isLt
  have needed : (position.val + n.val % 2 ^ k) % 2 ^ k = 0 := by
    rw [Nat.add_mod,Nat.mod_mod,← Nat.add_mod,vn,Nat.add_mod,Nat.mod_mod_of_dvd _ divides,← Nat.add_mod,
      show position.val + (2 ^ 64 - position.val) = 2 ^ 64 by omega]
    exact Nat.mod_eq_zero_of_dvd divides
  refine ⟨n.val % 2 ^ k,Nat.mod_lt _ pos,needed,?_⟩
  rw [← va]
  have skipped : (skip != 0#u64) = decide (skip.val ≠ 0) := by
    have e : skip = 0#u64 ↔ skip.val = 0 := UScalar.eq_equiv skip 0#u64
    apply Bool.eq_iff_iff.mpr
    simp [e]
  by_cases a : skip.val ≠ 0
  · by_cases b : skip.val < (n &&& m).val
    · refine ⟨0#u64,by rw [ite_eq_left ⟨a,b⟩]; rfl,?_⟩
      have b' : (n &&& m) > skip := b
      simp only [align.retained,core.num.U64.wrapping_neg,lift,bind_ok,sub,wsub,skipped,a,decide_true,ite_true,
        core.bool.Bool.then_some]
      rw [ite_eq_left b']
      simp [a]
    · refine ⟨n &&& m,by rw [ite_eq_right (fun h => b h.2)],?_⟩
      have b' : ¬ (n &&& m) > skip := b
      simp only [align.retained,core.num.U64.wrapping_neg,lift,bind_ok,sub,wsub,skipped,a,decide_true,ite_true,
        core.bool.Bool.then_some]
      rw [ite_eq_right b']
      simp [n]
  · refine ⟨n &&& m,by rw [ite_eq_right (fun h => a h.1)],?_⟩
    simp [align.retained,core.num.U64.wrapping_neg,lift,sub,wsub,skipped,a,core.bool.Bool.then_some,n]

section
variable {T0 : Type} (sink : core.ops.function.FnMut T0 Range Unit) (step : T0 → Range → T0)

theorem fits (x : Std.U64) (h : x.val < 2 ^ 32) :
    ∃ y : Std.U32, core.convert.num.TryFromU32U64.try_from x = ok (.Ok y) ∧ y.val = x.val := by
  refine ⟨UScalar.cast .U32 x,?_,?_⟩
  · unfold core.convert.num.TryFromU32U64.try_from core.num.tryFromUScalar
    rw [ite_eq_left (show x.val ≤ UScalar.max .U32 from by scalar_tac)]
  · rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt h

def nats (p : Range) : Nat × Nat := (p.1.val,p.2.val)

theorem tail_run (call : ∀ e r, sink.call_mut e r = ok ((),step e r)) (a b keep : Std.U64) (small : b.val < 2 ^ 32) (e : T0) :
    ∃ (out : List Range) (left : Std.U64), out.map nats = tail a.val b.val keep.val ∧
      left.val = keep.val - (b.val - a.val) ∧
      align.erase_tail sink a b keep e = ok (.Ok (),left,out.foldl step e) := by
  unfold align.erase_tail tail
  by_cases h : b ≤ a
  · have h' : b.val ≤ a.val := h
    refine ⟨[],keep,?_,by omega,by simp [h]⟩
    rw [ite_eq_right (by omega)]; rfl
  · have h' : a.val < b.val := Nat.not_le.mp h
    obtain ⟨i,sub1,wsub1,vi⟩ := Straight.minus64 b a (by omega)
    obtain ⟨s,es,vs⟩ : ∃ s : Std.U64, core.cmp.impls.OrdU64.min keep i = s ∧ s.val = min keep.val i.val :=
      ⟨_,rfl,by unfold core.cmp.impls.OrdU64.min; split <;> scalar_tac⟩
    obtain ⟨l,sub2,wsub2,vl⟩ := Straight.minus64 keep s (by omega)
    obtain ⟨m,add,wadd,vm⟩ := Straight.plus64 a s (by scalar_tac)
    obtain ⟨w,sub3,wsub3,vw⟩ := Straight.minus64 i s (by omega)
    by_cases g : m < b
    · have g' : m.val < b.val := g
      obtain ⟨x,try1,vx⟩ := fits m (by omega)
      obtain ⟨y,try2,vy⟩ := fits w (by omega)
      refine ⟨[(x,y)],l,?_,by omega,?_⟩
      · rw [ite_eq_left (by omega)]
        simp only [List.map_cons,List.map_nil,nats,vx,vy]
        congr 2 <;> omega
      · simp only [h,ite_false,lift,bind_ok,sub1,wsub1,es,sub2,wsub2,add,wadd,g,ite_true,sub3,wsub3,try1,try2,
          core.result.Result.Insts.CoreOpsTry.branch,call]
        rfl
    · have g' : b.val ≤ m.val := Nat.not_lt.mp g
      refine ⟨[],l,?_,by omega,?_⟩
      · rw [ite_eq_right (by omega)]; rfl
      · simp only [h,ite_false,lift,bind_ok,sub1,wsub1,es,sub2,wsub2,add,wadd,g]
        rfl

theorem wide (x : Std.U32) : (core.convert.num.FromU64U32.from x).val = x.val := by
  simp

theorem loop_run (call : ∀ e r, sink.call_mut e r = ok ((),step e r)) (last : Std.U64) (small : last.val < 2 ^ 32)
    (rs : List Range) (it : core.slice.iter.Iter Range)
    (hits : (core.iter.traits.iterator.IteratorSliceIter Range).Yields it rs) (keep a : Std.U64) (e : T0) :
    ∃ out : List Range, out.map nats = erased last.val rs a.val keep.val ∧
      align.trim_padding_loop sink it last keep e a = ok (.Ok (),out.foldl step e) := by
  induction hits generalizing keep a e with
  | @nil s t stop =>
    obtain ⟨out,left,shape,_,run⟩ := tail_run sink step call a last keep small e
    refine ⟨out,shape,?_⟩
    have stop' : core.slice.iter.IteratorSliceIter.next s = ok (none,t) := stop
    have body : align.trim_padding_loop.body sink last s keep e a = ok (.done (.Ok (),out.foldl step e)) := by
      simp [align.trim_padding_loop.body,stop',run,core.result.Result.Insts.CoreOpsTry.branch]
    unfold align.trim_padding_loop
    rw [loop.eq_def]
    simp only [body,bind_ok]
  | @cons s t r rs next rest ih =>
    have next' : core.slice.iter.IteratorSliceIter.next s = ok (some r,t) := next
    obtain ⟨b,n⟩ := r
    by_cases far : core.convert.num.FromU64U32.from b ≥ last
    · have far' : last.val ≤ b.val := by have : last.val ≤ (core.convert.num.FromU64U32.from b).val := far; rwa [wide] at this
      obtain ⟨out,left,shape,_,run⟩ := tail_run sink step call a last keep small e
      refine ⟨out,?_,?_⟩
      · rw [erased,ite_eq_left far']; exact shape
      · have body : align.trim_padding_loop.body sink last s keep e a = ok (.done (.Ok (),out.foldl step e)) := by
          unfold align.trim_padding_loop.body
          refine (Straight.pass next' _).trans ?_
          simp only [bind_ok,lift]
          change (if core.convert.num.FromU64U32.from b ≥ last then _ else _) = _
          rw [ite_eq_left far,run]
          simp [core.result.Result.Insts.CoreOpsTry.branch]
        unfold align.trim_padding_loop
        rw [loop.eq_def]
        simp only [body,bind_ok]
    · have near : b.val < last.val := by
        have : ¬ last.val ≤ (core.convert.num.FromU64U32.from b).val := far
        rw [wide] at this; omega
      obtain ⟨m,em,vm⟩ : ∃ m : Std.U64, core.cmp.impls.OrdU64.min (core.convert.num.FromU64U32.from b) last = m ∧
          m.val = b.val :=
        ⟨_,rfl,by have := wide b; unfold core.cmp.impls.OrdU64.min; split <;> scalar_tac⟩
      obtain ⟨z,add,wadd,vz⟩ := Straight.plus64 (core.convert.num.FromU64U32.from b) (core.convert.num.FromU64U32.from n)
        (by rw [wide,wide]; scalar_tac)
      rw [wide,wide] at vz
      obtain ⟨g,eg,vg⟩ : ∃ g : Std.U64, core.cmp.impls.OrdU64.max a z = g ∧ g.val = max a.val z.val :=
        ⟨_,rfl,by unfold core.cmp.impls.OrdU64.max; split <;> scalar_tac⟩
      obtain ⟨out,left,shape,vl,run⟩ := tail_run sink step call a m keep (by omega) e
      obtain ⟨more,shapes,runs⟩ := ih left g (out.foldl step e)
      refine ⟨out ++ more,?_,?_⟩
      · rw [List.map_append,shape,shapes,vm,vg,vz,vl,vm,erased,ite_eq_right (by change ¬ last.val ≤ b.val; omega)]
      · have body : align.trim_padding_loop.body sink last s keep e a = ok (.cont (t,left,out.foldl step e,g)) := by
          unfold align.trim_padding_loop.body
          refine (Straight.pass next' _).trans ?_
          simp only [bind_ok,lift]
          change (if core.convert.num.FromU64U32.from b ≥ last then _ else _) = _
          rw [ite_eq_right far,em,run]
          simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,add,wadd,eg]
          simp [add,wadd,eg]
        unfold align.trim_padding_loop at runs ⊢
        rw [loop.eq_def]
        simp only [body,bind_ok]
        rw [List.foldl_append]
        exact runs

open align.trim_padding.closure.Insts in
theorem behind (r : Range) (off : Std.U64) :
    CoreOpsFunctionFnMutTupleShared3PairU32U32Bool.call_mut sink off r =
      ok (decide (r.1.val + r.2.val ≤ off.val),off) := by
  obtain ⟨b,n⟩ := r
  obtain ⟨z,add,wadd,vz⟩ := Straight.plus64 (core.convert.num.FromU64U32.from b) (core.convert.num.FromU64U32.from n)
    (by rw [wide,wide]; scalar_tac)
  rw [wide,wide] at vz
  have e : (z ≤ off) = (b.val + n.val ≤ off.val) := by change (z.val ≤ off.val) = _; rw [vz]
  simp only [CoreOpsFunctionFnMutTupleShared3PairU32U32Bool.call_mut,lift,bind_ok]
  have same : decide (z ≤ off) = decide (b.val + n.val ≤ off.val) := by simp only [e]
  have last := congrArg (fun b => (ok (b,off) : Result (Bool × Std.U64))) same
  subst wadd
  first
  | exact last
  | exact (Straight.pass add fun i => ok (decide (i ≤ off),off)).trans last

/-- Earlier deletions split off by the search end before the padding starts. -/
theorem cut_exists (rs : List Range) (sorted : Sorted rs) (off : Nat) : ∃ cut ≤ rs.length,
    (∀ i (h : i < rs.length), i < cut ↔ rs[i].1.val + rs[i].2.val ≤ off) := by
  induction rs with
  | nil => exact ⟨0,by simp,by simp⟩
  | cons r rs ih =>
    obtain ⟨head,rest⟩ := List.pairwise_cons.mp sorted
    obtain ⟨cut,within,split⟩ := ih rest
    by_cases h : r.1.val + r.2.val ≤ off
    · refine ⟨cut + 1,by simp; omega,fun i hi => ?_⟩
      cases i with
      | zero => simp [h]
      | succ i => simpa using split i (by simpa using hi)
    · refine ⟨0,by simp,fun i hi => ?_⟩
      cases i with
      | zero => simp [h]
      | succ i =>
        have := head _ (List.getElem_mem (show i < rs.length by simpa using hi))
        simp; omega

/-- A live byte is erased exactly when `keep` live bytes come before it. -/
theorem trim (call : ∀ e r, sink.call_mut e r = ok ((),step e r)) (off last keep : Std.U64) (small : last.val < 2 ^ 32)
    (ranges : Slice Range) (sorted : Sorted ranges.val) (e : T0) :
    ∃ out : List Range, align.trim_padding sink off last keep ranges e = ok (.Ok (),out.foldl step e) ∧
      (∀ p ∈ out, off.val ≤ p.1.val ∧ 0 < p.2.val ∧ p.1.val + p.2.val ≤ last.val) ∧ Sorted out ∧
      ∀ i, off.val ≤ i → i < last.val → ((∃ p ∈ out, p.1.val ≤ i ∧ i < p.1.val + p.2.val) ↔
        live ranges.val i = true ∧ keep.val ≤ rank ranges.val off.val i) := by
  obtain ⟨cut,within,split⟩ := cut_exists ranges.val sorted off.val
  obtain ⟨first,find,vf⟩ := Straight.result (core.slice.Slice.partition_point.spec
    (align.trim_padding.closure.Insts.CoreOpsFunctionFnMutTupleShared3PairU32U32Bool sink) ranges off cut within
    (fun i h => by
      refine (behind sink _ off).trans ?_
      simp only [split i h]
      rfl))
  have rest : (ranges.drop first).val = ranges.val.drop cut := by simp [Slice.drop,vf]
  obtain ⟨out,shape,run⟩ := loop_run sink step call last small (ranges.val.drop cut) ⟨ranges.drop first,0⟩
    (by have := core.iter.traits.iterator.Iterator.Yields.ofSlice (ranges.drop first) 0
        rwa [List.drop_zero,rest] at this) keep off e
  have opened : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Range) ranges ⟨first⟩ =
      ok (ranges.drop first) := by
    change core.slice.index.SliceIndexRangeFromUsizeSlice.index _ _ = _
    rw [core.slice.index.SliceIndexRangeFromUsizeSlice.index,ite_eq_left (by rw [vf]; exact within)]
  obtain ⟨inside,apart⟩ := erased_shape last.val (ranges.val.drop cut) off.val keep.val
  rw [← shape] at inside apart
  refine ⟨out,?_,fun p mem => inside (nats p) (List.mem_map_of_mem mem),List.pairwise_map.mp apart,fun i from_ before => ?_⟩
  · simp only [align.trim_padding,find,bind_ok,opened,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
    exact run
  · have same : ∀ j, off.val ≤ j → live (ranges.val.drop cut) j = live ranges.val j := by
      intro j hj
      conv => rhs; rw [← List.take_append_drop cut ranges.val]
      unfold live
      rw [List.all_append]
      have : (ranges.val.take cut).all (fun r => !(decide (r.1.val ≤ j) && decide (j < r.1.val + r.2.val))) = true := by
        rw [List.all_eq_true]
        intro r mem
        obtain ⟨n,hn,rfl⟩ := List.getElem_of_mem mem
        have lt : n < cut := by simp at hn; omega
        have := (split n (by omega)).mp lt
        rw [List.getElem_take]
        simp; omega
      rw [this,Bool.true_and]
    have main := erased_covers last.val (ranges.val.drop cut) off.val keep.val i (sorted.drop) from_ before
    rw [← shape,same i from_,rank_same _ ranges.val off.val i (fun j h _ => same j h)] at main
    rw [← main]
    simp [covers,nats]
end

#print axioms retained_run
#print axioms trim

end DriftPadding
