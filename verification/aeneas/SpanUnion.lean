import SpanLast

/-! A set of spans built from any ranges holds exactly their bytes, and a gap separates its entries. -/
open Aeneas Aeneas.Std Result ControlFlow bald_elf_replace_spans
open core.iter.traits.iterator
namespace SpanUnion

set_option linter.unusedSimpArgs false

abbrev Range := Std.U64 × Std.U64

/-- The bytes of a range (start, size), with its end in unbounded arithmetic. -/
def Covers (r : Range) (a : Nat) : Prop := r.1.val ≤ a ∧ a < r.1.val + r.2.val

/-- The bytes of an entry, whose end is inclusive. -/
def Within (x : Occupied) (a : Nat) : Prop := x.first.val ≤ a ∧ a ≤ x.last.val

/-- The entry for a range, if it has bytes. -/
def entry (r : Range) : Option Occupied :=
  if r.2.val = 0 then none else some ⟨r.1, core.num.U64.saturating_add r.1 (Std.U64.wrapping_sub r.2 1#u64)⟩

theorem saturated (x y : Std.U64) : (core.num.U64.saturating_add x y).val = min (2^64 - 1) (x.val + y.val) := by
  unfold core.num.U64.saturating_add UScalar.saturating_add
  rw [UScalar.max_def]
  change (BitVec.ofNat 64 (min (2^64 - 1) (x.val + y.val))).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem occupied (r : Range) : Occupied.new r.1 r.2 = ok (entry r) := by
  have spec := Std.U64.checked_sub_bv_spec r.2 1#u64
  cases eq : Std.U64.checked_sub r.2 1#u64 <;> rw [eq] at spec <;> simp at spec
  · simp [Occupied.new, eq, spec, core.option.Try.branch, core.option.FromResidual.from_residual, lift, entry]
  · rename_i n
    have same : Std.U64.wrapping_sub r.2 1#u64 = n := by
      obtain ⟨z, _, run, val⟩ := Straight.minus64 r.2 1#u64 (by simp; omega)
      rw [run]; apply UScalar.eq_of_val_eq; simp at val; omega
    simp [Occupied.new, eq, core.option.Try.branch, lift, entry, same, show ¬ r.2.val = 0 by omega]

/-- Only a range of no size has no entry; the entry of another covers just its bytes. -/
theorem entry_exact (r : Range) :
    match entry r with
    | none => r.2.val = 0
    | some x => x.first = r.1 ∧ x.first.val ≤ x.last.val ∧ ∀ a : Std.U64, Within x a.val ↔ Covers r a.val := by
  unfold entry
  split
  · rename_i h; split at h <;> simp_all
  · rename_i x h
    split at h
    · simp at h
    · rename_i nz
      obtain ⟨z, _, run, val⟩ := Straight.minus64 r.2 1#u64 (by simp; omega)
      have last := saturated r.1 z
      rw [run] at h
      simp only [Option.some.injEq] at h
      subst h
      have small : r.1.val < 2^64 := r.1.bv.isLt
      simp at val
      refine ⟨rfl, by simp only [last]; omega, fun a => ?_⟩
      have top : a.val < 2^64 := a.bv.isLt
      simp only [Within, Covers, last]
      omega

/-- Whether the second entry starts no more than one byte after the end of the first. -/
def meets (c x : Occupied) : Bool := decide (x.first.val - 1 ≤ c.last.val)

def joined (c x : Occupied) : Occupied := { c with last := core.cmp.impls.OrdU64.max c.last x.last }

theorem join (c x : Occupied) :
    Occupied.join_if_connected c x = ok (meets c x, if meets c x then joined c x else c) := by
  have h : (core.num.U64.saturating_sub x.first 1#u64).val = x.first.val - 1 := by
    change (BitVec.ofNat 64 (max 0 (x.first.val - 1))).toNat = _
    have lim : x.first.val < 2^64 := x.first.bv.isLt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.max_eq_right (by omega)]
  by_cases near : x.first.val - 1 ≤ c.last.val
  · simp [Occupied.join_if_connected, lift, meets, joined, h, near]
  · simp [Occupied.join_if_connected, lift, meets, joined, h, near]

theorem joined_last (c x : Occupied) : (joined c x).last.val = max c.last.val x.last.val := by
  simp only [joined, core.cmp.impls.OrdU64.max]
  split <;> rename_i h <;> simp at h <;> omega

/-- For entries in order, the join holds the bytes of both and no others. -/
theorem join_exact (c x : Occupied) (order : c.first.val ≤ x.first.val) (near : meets c x) (a : Nat) :
    Within (joined c x) a ↔ Within c a ∨ Within x a := by
  simp only [meets, decide_eq_true_eq] at near
  simp only [Within, joined_last]
  simp only [joined]
  omega

/-- The entries left of a sorted list, given the one still growing. -/
def compact : Occupied → List Occupied → List Occupied
  | c, [] => [c]
  | c, x :: xs => if meets c x then compact (joined c x) xs else c :: compact x xs

theorem compact_exact (c : Occupied) (xs : List Occupied)
    (order : (c :: xs).Pairwise fun a b => a.first.val ≤ b.first.val) (a : Nat) :
    (∃ x ∈ compact c xs, Within x a) ↔ ∃ x ∈ c :: xs, Within x a := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp order
    rw [compact]
    split
    · rename_i near
      rw [ih (joined c x) (List.pairwise_cons.mpr ⟨fun y m => first y (List.mem_cons_of_mem _ m),
        (List.pairwise_cons.mp rest).2⟩)]
      simp only [List.mem_cons, exists_eq_or_imp, join_exact c x (first x (by simp)) near, or_assoc]
    · simp only [List.mem_cons, exists_eq_or_imp] at ih ⊢
      rw [ih x rest]

/-- At least one free byte lies between two entries. -/
def Gap (a b : Occupied) : Prop := a.last.val + 1 < b.first.val

theorem compact_gaps (c : Occupied) (xs : List Occupied) (some : ∀ x ∈ c :: xs, x.first.val ≤ x.last.val)
    (order : (c :: xs).Pairwise fun a b => a.first.val ≤ b.first.val) :
    (compact c xs).Pairwise Gap ∧ ∀ x ∈ compact c xs, c.first.val ≤ x.first.val ∧ x.first.val ≤ x.last.val := by
  induction xs generalizing c with
  | nil => simp [compact, some c (by simp)]
  | cons x xs ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp order
    rw [compact]
    split
    · refine ih (joined c x) ?_ (List.pairwise_cons.mpr ⟨fun y m => first y (List.mem_cons_of_mem _ m),
        (List.pairwise_cons.mp rest).2⟩)
      intro y mem
      rcases List.mem_cons.mp mem with rfl | later
      · have := some c (by simp)
        rw [joined_last]; simp only [joined]; omega
      · exact some y (by simp [later])
    · rename_i far
      simp only [meets, decide_eq_true_eq] at far
      obtain ⟨gaps, bounds⟩ := ih x (fun y m => some y (List.mem_cons_of_mem _ m)) rest
      have start := first x (by simp)
      refine ⟨List.pairwise_cons.mpr ⟨fun y m => ?_, gaps⟩, fun y mem => ?_⟩
      · have := (bounds y m).1
        simp only [Gap]; omega
      · rcases List.mem_cons.mp mem with rfl | later
        · exact ⟨le_rfl, some _ (by simp)⟩
        · exact ⟨start.trans (bounds y later).1, (bounds y later).2⟩

private theorem stop (lo hi : Std.Usize) (h : ¬ lo.val < hi.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (none,⟨lo,hi⟩) := by
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,h]

private theorem advance (lo hi : Std.Usize) (h : lo.val < hi.val) :
    ∃ j : Std.Usize, j.val = lo.val + 1 ∧
      core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (some lo,⟨j,hi⟩) := by
  have small : lo.val < UScalar.max .Usize := by
    have := UScalar.hmax hi
    rw [UScalar.max]; omega
  let j := UScalar.ofNatCore (ty := .Usize) (lo.val + 1) (Nat.lt_of_le_of_lt h hi.bv.isLt)
  have val : j.val = lo.val + 1 := rfl
  refine ⟨j,val,?_⟩
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,
    core.iter.range.UScalarStep.forward_checked,h,small]
  apply UScalar.eq_of_val_eq
  simp [val]

private theorem ended (i hi w : Std.Usize) (v : alloc.vec.Vec Occupied) (c : Occupied) (h : ¬ i.val < hi.val) :
    Spans.from_occupied_loop.body ⟨i,hi⟩ v c w = ok (done (v,c,w)) := by
  simp only [uncurry, Spans.from_occupied_loop.body, stop i hi h, bind_ok, bind_tc_ok]

/-- One step grows the current entry, or stores it where the next finished entry belongs. -/
private theorem turn (i hi w : Std.Usize) (v : alloc.vec.Vec Occupied) (c : Occupied)
    (more : i.val < hi.val) (len : hi.val = v.val.length) (low : w.val < i.val) :
    ∃ (j : Std.Usize) (u : alloc.vec.Vec Occupied) (d : Occupied) (k : Std.Usize),
      Spans.from_occupied_loop.body ⟨i,hi⟩ v c w = ok (cont (⟨j,hi⟩,u,d,k)) ∧ j.val = i.val + 1 ∧
      u.val.length = v.val.length ∧ k.val < j.val ∧
      u.val.take k.val ++ compact d (u.val.drop j.val) = v.val.take w.val ++ compact c (v.val.drop i.val) := by
  have inside : i.val < v.val.length := by omega
  obtain ⟨j,jv,next⟩ := advance i hi more
  obtain ⟨x,get,is⟩ := Straight.result (alloc.vec.Vec.index_usize_spec v i inside)
  have cut : v.val.drop i.val = x :: v.val.drop j.val := by
    rw [List.drop_eq_getElem_cons inside, jv]
    simp [is]
  simp only [uncurry, Spans.from_occupied_loop.body, next, bind_ok, bind_tc_ok, alloc.vec.Vec.index_slice_index, get, join]
  by_cases near : meets c x
  · simp only [near, ite_true, uncurry]
    exact ⟨j,v,joined c x,w,rfl,jv,rfl,by omega,by rw [cut, compact]; simp [near]⟩
  · have room : w.val < v.val.length := by omega
    obtain ⟨⟨old,back⟩,put,-,set⟩ := Straight.result (alloc.vec.Vec.index_mut_usize_spec v w room)
    obtain ⟨w1,checked,wrapping,wv⟩ := Straight.plusSize w 1#usize (by have := v.property; have one : (1#usize : Std.Usize).val = 1 := rfl; omega)
    simp only [uncurry, near, Bool.false_eq_true, ite_false, alloc.vec.Vec.index_mut_slice_index, put, lift, checked, wrapping,
      bind_ok, bind_tc_ok]
    have content : (back c).val = v.val.set w.val c := by simp [set]
    simp at wv
    refine ⟨j,back c,x,w1,rfl,jv,by simp [content],by omega,?_⟩
    rw [cut, compact, content, List.drop_set_of_lt (by omega), wv, List.take_set]
    rw [List.take_add_one, List.getElem?_eq_getElem room]
    simp only [Option.toList_some]
    rw [List.set_append_right _ _ (by simp)]
    simp [near, Nat.min_eq_left room.le]

/-- The loop writes finished entries below the one it reads, and ends with the last still to write. -/
private theorem loops (n : Nat) (i hi w : Std.Usize) (v : alloc.vec.Vec Occupied) (c : Occupied)
    (left : hi.val - i.val = n) (len : hi.val = v.val.length) (low : w.val < i.val) (inside : i.val ≤ hi.val) :
    ∃ (v' : alloc.vec.Vec Occupied) (c' : Occupied) (w' : Std.Usize),
      Spans.from_occupied_loop ⟨i,hi⟩ v c w = ok (v',c',w') ∧ w'.val < v'.val.length ∧
      v'.val.take w'.val ++ [c'] = v.val.take w.val ++ compact c (v.val.drop i.val) := by
  induction n generalizing i w v c with
  | zero =>
    refine ⟨v,c,w,?_,by omega,?_⟩
    · rw [Spans.from_occupied_loop, loop.eq_1]
      simp only [ended i hi w v c (by omega), bind_ok, bind_tc_ok]
    · rw [List.drop_eq_nil_of_le (by omega), compact]
  | succ n ih =>
    obtain ⟨j,u,d,k,body,jv,same,below,is⟩ := turn i hi w v c (by omega) len low
    obtain ⟨v',c',w',run,room,is'⟩ := ih j k u d (by omega) (by omega) below (by omega)
    refine ⟨v',c',w',?_,room,is'.trans is⟩
    rw [Spans.from_occupied_loop, loop.eq_1]
    simp only [body, bind_ok, bind_tc_ok]
    exact run

private theorem sorts : core.slice.Slice.KeyOrder
    Spans.from_occupied.closure.Insts.CoreOpsFunctionFnMutTupleShared0OccupiedU64
    core.cmp.OrdU64 () (fun a b : Occupied => decide (a.first.val < b.first.val)) := by
  refine ⟨⟨fun r => r.first,fun _ => rfl,fun a b => ?_⟩,?_,?_⟩
  · simp [core.cmp.impls.PartialOrdU64.lt]
  · intro a b h; simp at *; omega
  · intro a b c h g; simp at *; omega

/-- The set built from any entries holds the bytes of all of them, with a gap between its own. -/
theorem compacted (v : alloc.vec.Vec Occupied) (some : ∀ x ∈ v.val, x.first.val ≤ x.last.val) :
    ∃ out : alloc.vec.Vec Occupied, Spans.from_occupied v = ok out ∧ out.val.Pairwise Gap ∧
      (∀ x ∈ out.val, x.first.val ≤ x.last.val) ∧
      ∀ a, (∃ x ∈ out.val, Within x a) ↔ ∃ x ∈ v.val, Within x a := by
  obtain ⟨s,sorted,perm,order⟩ := Straight.result (core.slice.Slice.sort_unstable_by_key.spec _ _ v.slice () _ sorts)
  have order : s.val.Pairwise fun a b => a.first.val ≤ b.first.val := order.imp fun h => by simpa using h
  have some : ∀ x ∈ s.val, x.first.val ≤ x.last.val := fun x m => some x (perm.mem_iff.mp m)
  let u : alloc.vec.Vec Occupied := ⟨s⟩
  have uv : u.val = s.val := rfl
  have sv : (⟨s⟩ : alloc.vec.Vec Occupied).val = s.val := rfl
  match h : s.val with
  | [] =>
    refine ⟨u,?_,by simp [uv, h],by simp [uv, h],fun a => ?_⟩
    · simp only [uncurry, Spans.from_occupied, alloc.vec.Vec.deref_mut, lift, bind_ok, bind_tc_ok, sorted,
        alloc.vec.Vec.deref, core.slice.Slice.first, Slice.from_val, sv, h, List.head?_nil, core.option.Option.copied, u]
    · have : v.val = [] := by rw [h] at perm; exact perm.nil_eq.symm
      simp [uv, h, this]
  | c :: xs =>
    have len : (alloc.vec.Vec.len u).val = u.val.length := by simp
    have size : u.val.length = xs.length + 1 := by simp [uv, h]
    obtain ⟨v',c',w,run,room,is⟩ := loops _ 1#usize (alloc.vec.Vec.len u) 0#usize u c rfl len (by simp) (by simp; omega)
    have is : v'.val.take w.val ++ [c'] = compact c xs := by
      rw [is]; simp [uv, h]
    obtain ⟨⟨old,back⟩,put,-,set⟩ := Straight.result (alloc.vec.Vec.index_mut_usize_spec v' w room)
    obtain ⟨w1,checked,wrapping,wv⟩ := Straight.plusSize w 1#usize (by have := v'.property; have one : (1#usize : Std.Usize).val = 1 := rfl; omega)
    simp at wv
    obtain ⟨out,cut,kept⟩ := Straight.result (alloc.vec.Vec.truncate_spec (back c') w1)
    have kept : out.val = compact c xs := by
      rw [kept, ← is, wv]
      have content : (back c').val = v'.val.set w.val c' := by simp [set]
      rw [content, List.take_set, List.take_add_one, List.getElem?_eq_getElem room]
      simp only [Option.toList_some]
      rw [List.set_append_right _ _ (by simp)]
      simp [Nat.min_eq_left (show w.val ≤ v'.val.length by omega)]
    obtain ⟨gaps,bounds⟩ := compact_gaps c xs (h ▸ some) (h ▸ order)
    refine ⟨out,?_,kept ▸ gaps,fun x m => (bounds x (kept ▸ m)).2,fun a => ?_⟩
    · simp only [u] at run
      simp only [uncurry, Spans.from_occupied, alloc.vec.Vec.deref_mut, lift, bind_ok, bind_tc_ok, sorted,
        alloc.vec.Vec.deref, core.slice.Slice.first, Slice.from_val, sv, h, List.head?_cons, core.option.Option.copied,
        run, alloc.vec.Vec.index_mut_slice_index, put, checked, wrapping, cut]
    · rw [kept, compact_exact c xs (h ▸ order), ← h]
      exact exists_congr fun x => and_congr_left fun _ => perm.mem_iff

abbrev start := Spans.contains.closure.Insts.CoreOpsFunctionFnTupleShared2OccupiedBool

/-- A lookup in entries with gaps finds whether any holds the address. -/
theorem looked (v : alloc.vec.Vec Occupied) (gaps : v.val.Pairwise Gap)
    (some : ∀ x ∈ v.val, x.first.val ≤ x.last.val) (a : Std.U64) :
    ∃ b, Spans.contains v a = ok b ∧ (b = true ↔ ∃ x ∈ v.val, Within x a.val) := by
  have dv : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
  have order : SpanLast.Prefix (fun x : Occupied => decide (x.first ≤ a)) (alloc.vec.Vec.deref v).val := by
    rw [dv]
    refine (List.pairwise_iff_getElem.mpr fun i j hi hj lt => ?_)
    have g := List.pairwise_iff_getElem.mp gaps i j hi hj lt
    have s := some _ (List.getElem_mem hi)
    simp only [Gap] at g
    simp only [decide_eq_true_eq, UScalar.le_equiv]
    intro h
    change (v.val[j]).first.val ≤ _ at h
    omega
  have run := SpanLast.found (inst := start) (f := a) (fun x => rfl) (alloc.vec.Vec.deref v) order
  rw [dv] at run
  simp only [Spans.contains, run, bind_ok, bind_tc_ok]
  cases h : (v.val.filter fun x : Occupied => decide (x.first ≤ a)).getLast? with
  | none =>
    refine ⟨false,by simp [core.option.Option.is_some_and],?_⟩
    rw [List.getLast?_eq_none_iff, List.filter_eq_nil_iff] at h
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro x m w
    exact h x m (by simpa using w.1)
  | some x =>
    refine ⟨decide (x.last ≥ a),by simp [core.option.Option.is_some_and,
      Spans.contains.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared1OccupiedBool.call_once],?_⟩
    obtain ⟨before,split⟩ := List.getLast?_eq_some_iff.mp h
    have mem : x ∈ v.val.filter fun x : Occupied => decide (x.first ≤ a) := by rw [split]; simp
    obtain ⟨mem,low⟩ := List.mem_filter.mp mem
    simp at low
    constructor
    · intro high
      exact ⟨x,mem,low,by simpa using high⟩
    · rintro ⟨y,m,w⟩
      have kept : y ∈ before ++ [x] := by rw [← split]; exact List.mem_filter.mpr ⟨m,by simpa using w.1⟩
      rcases List.mem_append.mp kept with early | last
      · have g : (before ++ [x]).Pairwise Gap := by rw [← split]; exact gaps.filter _
        have g := (List.pairwise_append.mp g).2.2 y early x (by simp)
        simp only [Gap] at g
        have := w.2
        omega
      · obtain rfl : y = x := by simpa using last
        simpa using w.2

/-- Any set of ranges, in any order, holds exactly the addresses which one of them covers. -/
theorem membership {I J : Type} (source : core.iter.traits.collect.IntoIterator I Range J) (r : I) (j : J)
    (rs : List Range) (into : source.into_iter r = ok j) (yields : source.iteratorInst.Yields j rs)
    (bound : rs.length ≤ Usize.max) :
    ∃ v : alloc.vec.Vec Occupied, Spans.new source r = ok v ∧ v.val.Pairwise Gap ∧
      ∀ a : Std.U64, ∃ b, Spans.contains v a = ok b ∧ (b = true ↔ ∃ x ∈ rs, Covers x a.val) := by
  have entries := yields.filterMap (Spans.new.closure.Insts.CoreOpsFunctionFnMutTuplePairU64U64OptionOccupied source)
    () entry (fun x _ => by
      obtain ⟨first,size⟩ := x
      simp only [Spans.new.closure.Insts.CoreOpsFunctionFnMutTuplePairU64U64OptionOccupied.call_mut, uncurry,
        show Occupied.new first size = _ from occupied (first,size), bind_ok, bind_tc_ok])
  obtain ⟨w,all,same⟩ := entries.collect ((List.length_filterMap_le _ _).trans bound)
  have some : ∀ x ∈ w.val, x.first.val ≤ x.last.val := by
    intro x m
    rw [same] at m
    obtain ⟨r,-,is⟩ := List.mem_filterMap.mp m
    have h := entry_exact r
    rw [is] at h
    exact h.2.1
  obtain ⟨v,run,gaps,sound,exact⟩ := compacted w some
  refine ⟨v,?_,gaps,fun a => ?_⟩
  · simp only [Spans.new, into, bind_ok, bind_tc_ok, Iterator.filter_map.default, all, run]
  · obtain ⟨b,look,iff⟩ := looked v gaps sound a
    refine ⟨b,look,iff.trans ((exact a.val).trans ?_)⟩
    rw [same]
    constructor
    · rintro ⟨x,m,w⟩
      obtain ⟨r,mem,is⟩ := List.mem_filterMap.mp m
      have h := entry_exact r
      rw [is] at h
      exact ⟨r,mem,(h.2.2 a).mp w⟩
    · rintro ⟨r,mem,cover⟩
      have h := entry_exact r
      cases is : entry r with
      | none => rw [is] at h; simp only [Covers, h] at cover; omega
      | some x =>
        rw [is] at h
        exact ⟨x,List.mem_filterMap.mpr ⟨r,mem,is⟩,(h.2.2 a).mpr cover⟩

#print axioms join_exact
#print axioms compacted
#print axioms membership
end SpanUnion
