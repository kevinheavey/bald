import ResolveLoadOrder
import Straight
import LoopRounds

/-! The numbers that Bald gives to the loaded files, so that later stages
know which came first. GNU ld's scan visits each file at some rank, pass and
archive. Members of one visit come in the order of their extraction. -/
open Aeneas Aeneas.Std Result bald_resolve_load_order
open core.iter.traits.iterator
namespace LoadRanks
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

abbrev Visit := bald_resolve_scan_order.Visit

/-- One number for a visit and the place of a file in it. -/
def key (v : Visit) (place : Nat) : Nat :=
  v.rank.val * 2^96 + v.pass.val * 2^64 + v.archive.val * 2^32 + place

/-- It compares the rank first, then the pass, the archive and the place. -/
theorem key_order (v w : Visit) {p q : Nat} (hp : p < 2^32) (hq : q < 2^32) :
    key v p < key w q ↔ v.rank.val < w.rank.val ∨ (v.rank.val = w.rank.val ∧ (v.pass.val < w.pass.val ∨
      (v.pass.val = w.pass.val ∧ (v.archive.val < w.archive.val ∨ (v.archive.val = w.archive.val ∧ p < q))))) := by
  have := v.pass.bv.isLt; have := w.pass.bv.isLt; have := v.archive.bv.isLt; have := w.archive.bv.isLt
  unfold key
  simp only [UScalar.val,UScalarTy.numBits] at *
  omega

private theorem packed (r p a s : Nat) (hp : p < 2^32) (ha : a < 2^32) (hs : s < 2^32) :
    ((r <<< 96 ||| p <<< 64) ||| a <<< 32) ||| s = r * 2^96 + p * 2^64 + a * 2^32 + s := by
  have one : r <<< 96 ||| p <<< 64 = (r * 2^32 + p) <<< 64 := by
    rw [show r <<< 96 = (r <<< 32) <<< 64 by rw [← Nat.shiftLeft_add],← Nat.shiftLeft_or_distrib,
      ← Nat.shiftLeft_add_eq_or_of_lt hp,Nat.shiftLeft_eq r]
  have two : (r * 2^32 + p) <<< 64 ||| a <<< 32 = ((r * 2^32 + p) * 2^32 + a) <<< 32 := by
    rw [show (r * 2^32 + p) <<< 64 = ((r * 2^32 + p) <<< 32) <<< 32 by rw [← Nat.shiftLeft_add],← Nat.shiftLeft_or_distrib,
      ← Nat.shiftLeft_add_eq_or_of_lt ha,Nat.shiftLeft_eq (r * 2^32 + p)]
  rw [one,two,← Nat.shiftLeft_add_eq_or_of_lt hs,Nat.shiftLeft_eq]
  omega

theorem sweep_exact (v : Visit) (s : Std.U32) : ∃ k, v.sweep_key s = ok k ∧ k.val = key v s.val := by
  let up (x : Std.U32) : Std.U128 := core.convert.num.FromU128U32.from x
  have wide (x : Std.U32) : (up x).bv.toNat = x.val := core.convert.num.FromU128U32.from_val_eq x
  have small (x : Std.U32) : x.val < 2^32 := x.bv.isLt
  refine ⟨((⟨(up v.rank).bv <<< 96⟩ ||| ⟨(up v.pass).bv <<< 64⟩) ||| ⟨(up v.archive).bv <<< 32⟩) ||| up s,?_,?_⟩
  · unfold bald_resolve_scan_order.Visit.sweep_key
    simp only [lift,bind_ok]
    first
    | exact (Straight.pass (Straight.shl _ 96#i32 ⟨by decide,by decide⟩) _).trans
        ((Straight.pass (Straight.shl _ 64#i32 ⟨by decide,by decide⟩) _).trans
          (Straight.pass (Straight.shl _ 32#i32 ⟨by decide,by decide⟩) _))
    | rw [Straight.shlU128 _ 96#i32 ⟨by decide,by decide⟩,Straight.shlU128 _ 64#i32 ⟨by decide,by decide⟩,
        Straight.shlU128 _ 32#i32 ⟨by decide,by decide⟩]
      rfl
  · have shift (x : Std.U32) (n : Nat) (h : n ≤ 96) : ((up x).bv <<< n).toNat = x.val <<< n := by
      rw [BitVec.toNat_shiftLeft,wide]
      refine Nat.mod_eq_of_lt ?_
      rw [Nat.shiftLeft_eq]
      calc x.val * 2^n < 2^32 * 2^n := Nat.mul_lt_mul_of_pos_right (small x) (Nat.two_pow_pos n)
        _ = 2^(32+n) := (Nat.pow_add ..).symm
        _ ≤ 2^128 := Nat.pow_le_pow_right (by decide) (by omega)
    change (((((up v.rank).bv <<< 96) ||| ((up v.pass).bv <<< 64)) ||| ((up v.archive).bv <<< 32)) ||| (up s).bv).toNat = _
    simp only [BitVec.toNat_or]
    rw [shift _ _ (by decide),shift _ _ (by decide),shift _ _ (by decide),wide]
    exact packed _ _ _ _ (small _) (small _) (small _)

/-! ## Sorting -/

abbrev Row := Std.U128 × Std.Usize

def below (a b : Row) : Bool := decide (a.1.val < b.1.val ∨ a.1.val = b.1.val ∧ a.2.val < b.2.val)

theorem sorted (s : Slice Row) :
    ∃ out, core.slice.Slice.sort_unstable (Pair.Insts.CoreCmpOrd core.cmp.OrdU128 core.cmp.OrdUsize) s = ok out ∧
      out.val.Perm s.val ∧ out.val.Pairwise fun a b => below b a = false := by
  refine Straight.result (core.slice.Slice.sort_unstable.spec _ s below ⟨fun a b => ?_,?_,?_⟩)
  · have one (x y : Std.U128) : core.cmp.impls.PartialOrdU128.partial_cmp x y = some (compare x.val y.val) := rfl
    have two (x y : Std.Usize) : core.cmp.impls.PartialOrdUsize.partial_cmp x y = some (compare x.val y.val) := rfl
    obtain ⟨a,s⟩ := a
    obtain ⟨b,t⟩ := b
    change core.cmp.PartialOrd.lt_body (core.tuple.PartialOrdPair.partial_cmp core.cmp.OrdU128.partialOrdInst
      core.cmp.OrdUsize.partialOrdInst) _ _ = _
    simp only [core.cmp.PartialOrd.lt_body,core.tuple.PartialOrdPair.partial_cmp,below,liftFun2,lift,one,two,bind_ok]
    rcases Nat.lt_trichotomy a.val b.val with h | h | h
    · simp [Nat.compare_eq_lt.mpr h,h]
    · rcases Nat.lt_trichotomy s.val t.val with k | k | k
      · simp [Nat.compare_eq_eq.mpr h,Nat.compare_eq_lt.mpr k,h,k]
      · simp [Nat.compare_eq_eq.mpr h,Nat.compare_eq_eq.mpr k,h,k]
      · simp [Nat.compare_eq_eq.mpr h,Nat.compare_eq_gt.mpr k,h,show ¬ s.val < t.val by omega]
    · simp [Nat.compare_eq_gt.mpr h,show ¬ a.val < b.val by omega,show ¬ a.val = b.val by omega]
  · intro a b h; simp only [below,decide_eq_true_eq,decide_eq_false_iff_not] at *; omega
  · intro a b c h g; simp only [below,decide_eq_false_iff_not] at *; omega

/-! ## Numbering -/

/-- The number at a place of a table. -/
def at_ (v : List Std.U32) (f : Nat) : Nat := (v[f]?.map (·.val)).getD 0

/-- What a list of files writes: each file's position, counted from `c + 1`. -/
def stamped (xs : List Nat) (c : Nat) (old : Nat → Nat) (f : Nat) : Nat :=
  if f ∈ xs then c + xs.idxOf f + 1 else old f

theorem stamp {I : Type} (it : Iterator I Std.Usize)
    (body : core.iter.adapters.enumerate.Enumerate I × alloc.vec.Vec Std.U32 →
      Result (ControlFlow (core.iter.adapters.enumerate.Enumerate I × alloc.vec.Vec Std.U32) (alloc.vec.Vec Std.U32)))
    (stop : ∀ i j c v, it.next i = ok (none,j) → body (⟨i,c⟩,v) = ok (.done v))
    (step : ∀ i j x (c : Std.Usize) (v : alloc.vec.Vec Std.U32), it.next i = ok (some x,j) → x.val < v.val.length → c.val + 1 < 2^32 →
      ∃ (d : Std.Usize) (w : alloc.vec.Vec Std.U32) (y : Std.U32), body (⟨i,c⟩,v) = ok (.cont (⟨j,d⟩,w)) ∧ d.val = c.val + 1 ∧
        w.val = v.val.set x.val y ∧ y.val = c.val + 1)
    {i : I} {xs : List Std.Usize} (read : it.Yields i xs) :
    ∀ (c : Std.Usize) (v : alloc.vec.Vec Std.U32), c.val + xs.length < 2^32 → (xs.map (·.val)).Nodup → (∀ x ∈ xs, x.val < v.val.length) →
      ∃ w, loop body (⟨i,c⟩,v) = ok w ∧ w.val.length = v.val.length ∧
        ∀ f, at_ w.val f = stamped (xs.map (·.val)) c.val (at_ v.val) f := by
  induction read with
  | nil end_ =>
    intro c v _ _ _
    exact ⟨v,LoopRounds.last (stop _ _ _ _ end_),rfl,fun f => by simp [stamped]⟩
  | @cons i j x xs next rest ih =>
    intro c v room once inside
    simp only [List.length_cons] at room
    obtain ⟨d,w,y,run,ed,ew,ey⟩ := step i j x c v next (inside x (by simp)) (by omega)
    simp only [List.map_cons,List.nodup_cons] at once
    have size : w.val.length = v.val.length := by rw [ew,List.length_set]
    obtain ⟨z,more,len,values⟩ := ih d w (by omega) once.2 (fun a h => by rw [size]; exact inside a (by simp [h]))
    refine ⟨z,(LoopRounds.more run).trans more,len.trans size,fun f => ?_⟩
    rw [values f]
    have here := inside x (by simp)
    unfold stamped
    simp only [List.map_cons,List.mem_cons]
    by_cases mem : f ∈ xs.map (·.val)
    · have ne : x.val ≠ f := fun e => once.1 (e ▸ mem)
      simp only [mem,or_true,ite_true,List.idxOf_cons_ne _ ne]
      omega
    · by_cases e : f = x.val
      · subst e
        simp only [mem,true_or,ite_true,ite_false,List.idxOf_cons_self]
        simp [at_,ew,here,ey]
      · simp only [mem,e,or_self,ite_false]
        simp [at_,ew,List.getElem?_set_ne (Ne.symm e)]

/-! ## The order of the visits -/

/-- The live files, as rows of the sort. -/
def rows (live : List Bool) (visits : List Visit) (place : Nat → Nat) (n : Nat) : List (Nat × Nat) :=
  (List.range n).filterMap fun f => match live[f]?,visits[f]? with
    | some true,some v => some (key v (place f),f)
    | _,_ => none

theorem gather (live : Slice Bool) (visits : Slice Visit) (ordinal : Slice Std.U32)
    (sizes : visits.val.length = live.val.length ∧ ordinal.val.length = live.val.length) :
    ∀ (n : Nat) (i : Std.Usize) (keyed : alloc.vec.Vec Row), i.val + n = live.val.length →
      keyed.val.map (fun p => (p.1.val,p.2.val)) = rows live.val visits.val (at_ ordinal.val) i.val →
      ∃ out, visit_order_loop ⟨i,Slice.len live⟩ live visits ordinal keyed = ok out ∧
        out.val.map (fun p => (p.1.val,p.2.val)) = rows live.val visits.val (at_ ordinal.val) live.val.length := by
  intro n
  induction n with
  | zero =>
    intro i keyed e h
    refine ⟨keyed,?_,by rw [h]; congr 1⟩
    refine LoopRounds.last ?_
    refine (Straight.pass (LoopRounds.noNumber i (Slice.len live) (by simp [Slice.len_val]; omega)) _).trans ?_
    rfl
  | succ n ih =>
    intro i keyed e h
    have hi : i.val < live.val.length := by omega
    obtain ⟨j,ej,next⟩ := LoopRounds.number i (Slice.len live) (by simpa [Slice.len_val] using hi)
    obtain ⟨b,r1,e1⟩ := Straight.result (Slice.index_usize_spec live i hi)
    have hv : i.val < visits.val.length := by omega
    have ho : i.val < ordinal.val.length := by omega
    obtain ⟨v,r2,e2⟩ := Straight.result (Slice.index_usize_spec visits i hv)
    obtain ⟨o,r3,e3⟩ := Straight.result (Slice.index_usize_spec ordinal i ho)
    have grow : rows live.val visits.val (at_ ordinal.val) (i.val+1) = rows live.val visits.val (at_ ordinal.val) i.val ++
        (if b = true then [(key v o.val,i.val)] else []) := by
      unfold rows
      rw [List.range_succ,List.filterMap_append]
      congr 1
      have place : at_ ordinal.val i.val = o.val := by simp [at_,List.getElem?_eq_getElem ho,e3]
      cases b <;> simp [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hv,← e1,← e2,place]
    have short : keyed.val.length ≤ i.val := by
      have := congrArg List.length h
      rw [List.length_map] at this
      rw [this]
      exact (List.length_filterMap_le _ _).trans (by simp)
    cases b with
    | false =>
      obtain ⟨out,run,is⟩ := ih j keyed (by omega) (by rw [h,ej,grow]; simp)
      refine ⟨out,(LoopRounds.more ?_).trans run,is⟩
      refine (Straight.pass next _).trans ?_
      exact Straight.pass r1 _
    | true =>
      obtain ⟨k,r4,e4⟩ := sweep_exact v o
      obtain ⟨more,r5,e5⟩ := Straight.result (alloc.vec.Vec.push_spec keyed (k,i) (by
        have := live.property; show keyed.val.length < _; omega))
      have e5 : more.val = keyed.val ++ [(k,i)] := by simpa using e5
      obtain ⟨out,run,is⟩ := ih j more (by omega) (by rw [e5,List.map_append,h,ej,grow]; simp [e4])
      refine ⟨out,(LoopRounds.more ?_).trans run,is⟩
      refine (Straight.pass next _).trans ((Straight.pass r1 _).trans ?_)
      exact (Straight.pass r2 _).trans ((Straight.pass r3 _).trans ((Straight.pass r4 _).trans (Straight.pass r5 _)))

theorem order_exact (live : Slice Bool) (visits : Slice Visit) (ordinal : Slice Std.U32)
    (sizes : visits.val.length = live.val.length ∧ ordinal.val.length = live.val.length) :
    ∃ out : alloc.vec.Vec Std.Usize, visit_order live visits ordinal = ok out ∧
      ∃ rs : List (Nat × Nat), rs.Perm (rows live.val visits.val (at_ ordinal.val) live.val.length) ∧
        (rs.Pairwise fun a b => ¬(b.1 < a.1 ∨ b.1 = a.1 ∧ b.2 < a.2)) ∧ out.val.map (·.val) = rs.map Prod.snd := by
  obtain ⟨keyed,run,is⟩ := gather live visits ordinal sizes live.val.length 0#usize (alloc.vec.Vec.new _) (by simp) (by simp [rows])
  obtain ⟨s,sort,perm,order⟩ := sorted (alloc.vec.Vec.deref_mut keyed).1
  let back : alloc.vec.Vec Row := (alloc.vec.Vec.deref_mut keyed).2 s
  have yields := (Iterator.Yields.ofVec back).map visit_order.closure.Insts.CoreOpsFunctionFnMutTuplePairU128UsizeUsize ()
    Prod.snd (fun x _ => rfl)
  obtain ⟨out,collect,value⟩ := yields.collect (by rw [List.length_map]; exact back.property)
  refine ⟨out,?_,s.val.map (fun p => (p.1.val,p.2.val)),?_,?_,?_⟩
  · unfold visit_order
    refine (Straight.pass run _).trans ?_
    refine (Straight.pass (x := alloc.vec.Vec.deref_mut keyed) rfl _).trans ((Straight.pass sort _).trans ?_)
    exact (Straight.pass (x := back) rfl _).trans ((Straight.pass rfl _).trans collect)
  · rw [← is]; exact perm.map _
  · rw [List.pairwise_map]
    exact order.imp fun h => by simpa [below] using h
  · rw [value]
    show (s.val.map Prod.snd).map _ = _
    simp [List.map_map,Function.comp_def]

/-- The place of a file among the extracted members, from one on, or zero
for a file that the command names. -/
def place (extracted : List Nat) (f : Nat) : Nat := if f ∈ extracted then extracted.idxOf f + 1 else 0

/-- GNU ld loads `a` before `b`. -/
def Sooner (visits : List Visit) (extracted : List Nat) (a b : Nat) : Prop :=
  ∃ v w, visits[a]? = some v ∧ visits[b]? = some w ∧
    (v.rank.val < w.rank.val ∨ (v.rank.val = w.rank.val ∧ (v.pass.val < w.pass.val ∨
      (v.pass.val = w.pass.val ∧ (v.archive.val < w.archive.val ∨
        (v.archive.val = w.archive.val ∧ place extracted a < place extracted b))))))

private theorem sliceFrom (s : Slice Std.Usize) (k : Nat) : (IteratorSliceIter Std.Usize).Yields ⟨s,k⟩ (s.val.drop k) := by
  generalize h : s.val.drop k = xs
  induction xs generalizing k with
  | nil => exact .nil (LoopRounds.noItem s k h)
  | cons x xs ih => exact .cons (LoopRounds.item s k x xs h).1 (ih _ (LoopRounds.item s k x xs h).2.1)

private theorem one_round (c : Std.Usize) (x : Std.Usize) (v : alloc.vec.Vec Std.U32) (hx : x.val < v.val.length)
    (room : c.val + 1 < 2^32) : ∃ (d : Std.Usize) (y : Std.U32), c + 1#usize = ok d ∧ d.val = c.val + 1 ∧
      UScalar.cast .U32 c + 1#u32 = ok y ∧ Std.U32.wrapping_add (UScalar.cast .U32 c) 1#u32 = y ∧ y.val = c.val + 1 ∧
      ∃ back : Std.U32 → alloc.vec.Vec Std.U32, ∃ old,
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) v x = ok (old,back) ∧ (back y).val = v.val.set x.val y := by
  have cast : (UScalar.cast .U32 c : Std.U32).val = c.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by change c.val < 2^32; omega)
  obtain ⟨d,r1,_,e1⟩ := Straight.plusSize c 1#usize (by scalar_tac)
  obtain ⟨y,r2,w2,e2⟩ := Straight.plus32 (UScalar.cast .U32 c) 1#u32 (by rw [cast]; scalar_tac)
  obtain ⟨⟨old,back⟩,r3,e3⟩ := Straight.result (alloc.vec.Vec.index_mut_usize_spec v x hx)
  refine ⟨d,y,r1,e1,r2,w2,by rw [e2,cast]; rfl,back,old,(alloc.vec.Vec.index_mut_slice_index v x).trans r3,?_⟩
  have e3 : back = v.set x := e3.2
  rw [e3]; simp

theorem first_loop (extracted : Slice Std.Usize) (v : alloc.vec.Vec Std.U32) (room : extracted.val.length < 2^32)
    (once : (extracted.val.map (·.val)).Nodup) (inside : ∀ x ∈ extracted.val, x.val < v.val.length) :
    ∃ w, ranks_loop0 ⟨⟨extracted,0⟩,0#usize⟩ v = ok w ∧ w.val.length = v.val.length ∧
      ∀ f, at_ w.val f = stamped (extracted.val.map (·.val)) 0 (at_ v.val) f := by
  have read := sliceFrom extracted 0
  rw [List.drop_zero] at read
  refine stamp _ (fun p => ranks_loop0.body p.1 p.2) ?_ ?_ read 0#usize v (by simpa using room) once inside
  · intro i j c v h
    refine (Straight.pass (x := (none,⟨j,c⟩)) ?_ _).trans rfl
    exact (Straight.pass h _).trans rfl
  · intro i j x c v h hx r
    obtain ⟨d,y,r1,e1,r2,w2,e2,back,old,r3,e3⟩ := one_round c x v hx r
    refine ⟨d,back y,y,?_,e1,e3,e2⟩
    refine (Straight.pass (x := (some (c,x),⟨j,d⟩)) ?_ _).trans ?_
    · exact (Straight.pass h _).trans (Straight.pass r1 _)
    · refine (Straight.pass (x := UScalar.cast .U32 c) rfl _).trans ?_
      first
      | exact (Straight.pass r2 _).trans (Straight.pass r3 _)
      | refine (Straight.pass r3 _).trans ?_
        exact Straight.pass (x := y) (congrArg ok w2) _

theorem second_loop (order : alloc.vec.Vec Std.Usize) (v : alloc.vec.Vec Std.U32) (room : order.val.length < 2^32)
    (once : (order.val.map (·.val)).Nodup) (inside : ∀ x ∈ order.val, x.val < v.val.length) :
    ∃ w, ranks_loop1 ⟨order,0#usize⟩ v = ok w ∧ w.val.length = v.val.length ∧
      ∀ f, at_ w.val f = stamped (order.val.map (·.val)) 0 (at_ v.val) f := by
  refine stamp _ (fun p => ranks_loop1.body p.1 p.2) ?_ ?_ (Iterator.Yields.ofVec order) 0#usize v (by simpa using room) once inside
  · intro i j c v h
    refine (Straight.pass (x := (none,⟨j,c⟩)) ?_ _).trans rfl
    exact (Straight.pass h _).trans rfl
  · intro i j x c v h hx r
    obtain ⟨d,y,r1,e1,r2,w2,e2,back,old,r3,e3⟩ := one_round c x v hx r
    refine ⟨d,back y,y,?_,e1,e3,e2⟩
    refine (Straight.pass (x := (some (c,x),⟨j,d⟩)) ?_ _).trans ?_
    · exact (Straight.pass h _).trans (Straight.pass r1 _)
    · refine (Straight.pass (x := UScalar.cast .U32 c) rfl _).trans ?_
      first
      | exact (Straight.pass r2 _).trans (Straight.pass r3 _)
      | refine (Straight.pass r3 _).trans ?_
        exact Straight.pass (x := y) (congrArg ok w2) _

theorem rows_mem {live : List Bool} {visits : List Visit} {place : Nat → Nat} {k f : Nat} :
    (k,f) ∈ rows live visits place live.length ↔ live[f]? = some true ∧ ∃ v, visits[f]? = some v ∧ k = key v (place f) := by
  unfold rows
  simp only [List.mem_filterMap,List.mem_range]
  constructor
  · rintro ⟨g,_,h⟩
    split at h
    · cases h; exact ⟨‹_›,_,‹_›,rfl⟩
    · cases h
  · rintro ⟨l,v,h,rfl⟩
    exact ⟨f,(List.getElem?_eq_some_iff.mp l).1,by simp [l,h]⟩

theorem rows_once (live : List Bool) (visits : List Visit) (place : Nat → Nat) (n : Nat) :
    ((rows live visits place n).map Prod.snd).Nodup := by
  have sub : ((rows live visits place n).map Prod.snd).Sublist (List.range n) := by
    unfold rows
    induction List.range n with
    | nil => simp
    | cons f fs ih =>
      rw [List.filterMap_cons]
      split
      · exact ih.cons f
      · rename_i p h
        split at h
        · cases h; exact ih.cons_cons f
        · cases h
  exact sub.nodup List.nodup_range

/-- Every live file gets a number of its own, and others get zero. A file
that loads sooner has the smaller number. -/
theorem ranks_exact (live : Slice Bool) (extracted : Slice Std.Usize) (visits : Slice Visit)
    (few : live.val.length < 2^31) (size : visits.val.length = live.val.length)
    (once : (extracted.val.map (·.val)).Nodup) (inside : ∀ f ∈ extracted.val, f.val < live.val.length) :
    ∃ out : alloc.vec.Vec Std.U32, ranks live extracted (some visits) none = ok (.Ok out) ∧ out.val.length = live.val.length ∧
      (∀ f, at_ out.val f = 0 ↔ live.val[f]? ≠ some true) ∧
      (∀ a b, live.val[a]? = some true → live.val[b]? = some true → at_ out.val a = at_ out.val b → a = b) ∧
      ∀ a b, live.val[a]? = some true → live.val[b]? = some true → Sooner visits.val (extracted.val.map (·.val)) a b →
        at_ out.val a < at_ out.val b := by
  have wide : live.val.length < 2147483648 := few
  -- The guard passes.
  have guard : anyhow.__private.not Bool.Insts.Anyhow__privateNotBool
      (decide ((Slice.len live).val < (2147483648#usize).val)) = ok false := by
    have : (Slice.len live).val < (2147483648#usize).val := by simpa [Slice.len_val] using wide
    rw [decide_eq_true this]; rfl
  obtain ⟨zero,r1,e1,_⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneU32 0#u32 (Slice.len live) rfl)
  have e1 : zero.val = List.replicate live.val.length 0#u32 := by simpa [Slice.len_val] using e1
  have l1 : zero.val.length = live.val.length := by rw [e1,List.length_replicate]
  have none_ : ∀ (l : List Std.U32) (n f : Nat), l = List.replicate n 0#u32 → at_ l f = 0 := by
    rintro _ n f rfl
    unfold at_
    rw [List.getElem?_replicate]
    split <;> rfl
  have short : extracted.val.length ≤ live.val.length := by
    have sub : extracted.val.map (·.val) ⊆ List.range live.val.length := by
      intro f hf
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hf
      exact List.mem_range.mpr (inside x hx)
    simpa using (List.subperm_of_subset once sub).length_le
  obtain ⟨ord,r2,l2,e2⟩ := first_loop extracted zero (by omega) once (by rw [l1]; exact inside)
  have places : at_ ord.val = place (extracted.val.map (·.val)) := by
    funext f
    rw [e2 f]
    unfold stamped place
    split
    · omega
    · exact none_ _ _ _ e1
  have dv : (alloc.vec.Vec.deref ord).val = ord.val := by unfold alloc.vec.Vec.deref; exact Slice.from_val _ _
  obtain ⟨order,r3,rs,perm,sorted_,e3⟩ := order_exact live visits (alloc.vec.Vec.deref ord) ⟨size,by rw [dv,l2,l1]⟩
  rw [dv,places] at perm
  have nodup : (order.val.map (·.val)).Nodup := by
    rw [e3]; exact (perm.map _).nodup_iff.mpr (rows_once _ _ _ _)
  have member : ∀ f, f ∈ order.val.map (·.val) ↔ live.val[f]? = some true := by
    intro f
    rw [e3,(perm.map _).mem_iff]
    constructor
    · intro h
      obtain ⟨⟨k,g⟩,inRows,rfl⟩ := List.mem_map.mp h
      exact (rows_mem.mp inRows).1
    · intro h
      obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp h
      exact List.mem_map.mpr ⟨(_,f),rows_mem.mpr ⟨h,_,List.getElem?_eq_getElem (size ▸ lt),rfl⟩,rfl⟩
  have within : ∀ x ∈ order.val, x.val < live.val.length := fun x hx =>
    (List.getElem?_eq_some_iff.mp ((member x.val).mp (List.mem_map_of_mem hx))).1
  have shortened : order.val.length ≤ live.val.length := by
    have sub : order.val.map (·.val) ⊆ List.range live.val.length := by
      intro f hf
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hf
      exact List.mem_range.mpr (within x hx)
    simpa using (List.subperm_of_subset nodup sub).length_le
  obtain ⟨blank,r4,_,e4⟩ := Straight.result (core.slice.Slice.fill.spec core.clone.CloneU32 (alloc.vec.Vec.deref_mut ord).1 0#u32 (by simp))
  let cleared : alloc.vec.Vec Std.U32 := (alloc.vec.Vec.deref_mut ord).2 blank
  have l4 : cleared.val.length = live.val.length := by
    show blank.val.length = _
    rw [e4,List.length_replicate]; exact l2.trans l1
  obtain ⟨out,r5,l5,e5⟩ := second_loop order cleared (by omega) nodup (by rw [l4]; exact within)
  have value : ∀ f, at_ out.val f = if live.val[f]? = some true then (order.val.map (·.val)).idxOf f + 1 else 0 := by
    intro f
    rw [e5 f]
    unfold stamped
    simp only [member f]
    split
    · omega
    · exact none_ _ _ _ e4
  refine ⟨out,?_,l5.trans l4,fun f => ?_,fun a b ha hb h => ?_,fun a b ha hb soon => ?_⟩
  · unfold ranks
    refine (Straight.pass guard _).trans ?_
    refine (Straight.pass r1 _).trans ?_
    refine (Straight.pass (show core.slice.Slice.iter extracted = ok ⟨extracted,0⟩ from rfl) _).trans ?_
    refine (Straight.pass (show Iterator.enumerate.trait_default (IteratorSliceIter Std.Usize) ⟨extracted,0⟩ =
      ok ⟨⟨extracted,0⟩,0#usize⟩ from rfl) _).trans ((Straight.pass r2 _).trans ?_)
    refine (Straight.pass (x := order) ((Straight.pass (show core.option.Option.unwrap (some visits) = ok visits from rfl) _).trans r3) _).trans ?_
    refine (Straight.pass (show lift (alloc.vec.Vec.deref_mut ord) = ok (alloc.vec.Vec.deref_mut ord) from rfl) _).trans ((Straight.pass r4 _).trans ?_)
    refine (Straight.pass (show alloc.vec.IntoIteratorVec.into_iter order = ok order from rfl) _).trans ?_
    refine (Straight.pass (show Iterator.enumerate.trait_default (IteratorVecIntoIter Std.Usize) order =
      ok ⟨order,0#usize⟩ from rfl) _).trans ?_
    exact Straight.pass r5 _
  · rw [value f]; split <;> simp [*]
  · rw [value a,value b,ite_eq_left ha,ite_eq_left hb] at h
    exact (List.idxOf_inj ((member a).mpr ha)).mp (by omega)
  · rw [value a,value b,ite_eq_left ha,ite_eq_left hb]
    have ma := (member a).mpr ha
    have mb := (member b).mpr hb
    refine Nat.add_lt_add_right (Nat.lt_of_not_le fun le => ?_) 1
    obtain ⟨v,w,va,wb,less⟩ := soon
    have bound : ∀ f, place (extracted.val.map (·.val)) f < 2^32 := by
      intro f
      unfold place
      split
      · have := List.idxOf_lt_length_of_mem ‹_›
        rw [List.length_map] at this
        omega
      · decide
    have keys : key v (place (extracted.val.map (·.val)) a) < key w (place (extracted.val.map (·.val)) b) :=
      (key_order v w (bound a) (bound b)).mpr less
    rw [e3] at le ma mb
    have ia := List.idxOf_lt_length_of_mem ma
    have ib := List.idxOf_lt_length_of_mem mb
    rw [List.length_map] at ia ib
    -- The rows at these positions belong to the two files.
    have row : ∀ f u (hf : (rs.map Prod.snd).idxOf f < rs.length), visits.val[f]? = some u → f ∈ rs.map Prod.snd →
        rs[(rs.map Prod.snd).idxOf f] = (key u (place (extracted.val.map (·.val)) f),f) := by
      intro f u hf hu mem
      have second : rs[(rs.map Prod.snd).idxOf f].2 = f := by
        have := List.getElem_idxOf (List.idxOf_lt_length_of_mem mem)
        rwa [List.getElem_map] at this
      have inRows := perm.mem_iff.mp (List.getElem_mem hf)
      generalize rs[(rs.map Prod.snd).idxOf f] = r at second inRows
      obtain ⟨k,g⟩ := r
      cases second
      obtain ⟨_,u',hu',rfl⟩ := rows_mem.mp inRows
      rw [hu] at hu'
      cases hu'
      rfl
    have ra := row a v ia va ma
    have rb := row b w ib wb mb
    rcases Nat.lt_or_eq_of_le le with lt | eq
    · have no := List.pairwise_iff_getElem.mp sorted_ _ _ ib ia lt
      rw [ra,rb] at no
      exact no (.inl keys)
    · have := (List.idxOf_inj mb).mp eq
      subst this
      rw [va] at wb
      cases wb
      exact Nat.lt_irrefl _ keys

#print axioms ranks_exact
end LoadRanks
