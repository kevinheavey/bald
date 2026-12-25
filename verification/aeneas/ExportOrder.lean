import LayoutDynGnuOrder
import LoopRounds
import Straight

/-! `.gnu.hash` needs the exported symbols of one bucket side by side. Workers count their runs of symbols by the high bits
of the bucket, prefix sums give each run its own slots, and a second pass sorts each group by the low bits. The result is the
stable sort by bucket: a symbol goes after those of lower buckets and the earlier ones of its own. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_layout_dyn_gnu_order
namespace ExportOrder
set_option maxHeartbeats 1000000
-- Each mode leaves the other's rewrites unused.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Slots of a stable sort -/

/-- How many of the buckets in `xs` come before `b`. -/
def below (xs : List Nat) (b : Nat) : Nat := xs.countP (· < b)

/-- The place of item `k` in a stable sort by bucket: after all items of earlier buckets and the earlier items of its own. -/
def slot (xs : List Nat) (k : Nat) : Nat := below xs (xs.getD k 0) + (xs.take k).count (xs.getD k 0)

theorem below_succ (xs : List Nat) (b : Nat) : below xs (b+1) = below xs b + xs.count b := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [below,List.countP_cons,List.count_cons,decide_eq_true_eq,beq_iff_eq] at *
    split_ifs <;> omega

private theorem below_mono (xs : List Nat) {a b : Nat} (h : a ≤ b) : below xs a ≤ below xs b :=
  List.countP_mono_left fun x _ lt => by simp only [decide_eq_true_eq] at *; omega

private theorem earlier (xs : List Nat) {k l : Nat} (kl : k < l) (fits : l ≤ xs.length) :
    (xs.take k).count (xs.getD k 0) < (xs.take l).count (xs.getD k 0) := by
  have inside : k < xs.length := by omega
  have more : (xs.take (k+1)).count (xs.getD k 0) = (xs.take k).count (xs.getD k 0) + 1 := by
    rw [List.take_succ_eq_append_getElem inside,List.count_append]
    simp [List.getD_eq_getElem?_getD,inside]
  have le := (List.take_sublist_take_left (l := xs) (show k+1 ≤ l by omega)).count_le (xs.getD k 0)
  omega

private theorem slot_below (xs : List Nat) {k : Nat} (h : k < xs.length) : slot xs k < below xs (xs.getD k 0 + 1) := by
  have := earlier xs h (Nat.le_refl _)
  rw [List.take_length] at this
  rw [below_succ,slot]
  omega

/-- Items of a lower bucket come first, and items of one bucket keep their order. -/
theorem slot_order (xs : List Nat) {k l : Nat} (hk : k < xs.length) (hl : l < xs.length)
    (h : xs.getD k 0 < xs.getD l 0 ∨ xs.getD k 0 = xs.getD l 0 ∧ k < l) : slot xs k < slot xs l := by
  rcases h with lt | ⟨eq,lt⟩
  · have a := slot_below xs hk
    have b := below_mono xs (show xs.getD k 0 + 1 ≤ xs.getD l 0 from lt)
    have c : below xs (xs.getD l 0) ≤ slot xs l := Nat.le_add_right _ _
    omega
  · have := earlier xs lt (Nat.le_of_lt hl)
    rw [slot,slot,← eq]
    omega

/-- Every slot of the output is some item's, and no two items share one. -/
theorem slots_perm (xs : List Nat) : ((List.range xs.length).map (slot xs)).Perm (List.range xs.length) := by
  have nodup : ((List.range xs.length).map (slot xs)).Nodup := by
    refine List.Nodup.map_on ?_ List.nodup_range
    intro k hk l hl same
    rw [List.mem_range] at hk hl
    by_contra ne
    have : slot xs k < slot xs l ∨ slot xs l < slot xs k := by
      rcases Nat.lt_trichotomy (xs.getD k 0) (xs.getD l 0) with h | h | h
      · exact .inl (slot_order xs hk hl (.inl h))
      · rcases Nat.lt_or_gt_of_ne ne with o | o
        · exact .inl (slot_order xs hk hl (.inr ⟨h,o⟩))
        · exact .inr (slot_order xs hl hk (.inr ⟨h.symm,o⟩))
      · exact .inr (slot_order xs hl hk (.inl h))
    omega
  refine (List.subperm_of_subset nodup ?_).perm_of_length_le (by simp)
  intro x hx
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
  rw [List.mem_range] at *
  exact Nat.lt_of_lt_of_le (slot_below xs hk) List.countP_le_length

/-! # Counters -/

def nats (xs : List Std.U32) : List Nat := xs.map (·.val)

private theorem nats_get (xs : List Std.U32) (b : Nat) (h : b < xs.length) : (nats xs).getD b 0 = (xs[b]).val := by
  simp [nats,List.getD_eq_getElem?_getD,h]

/-- One more at `b`. -/
def bump (xs : List Nat) (b : Nat) : List Nat := xs.set b (xs.getD b 0 + 1)

private theorem bump_get (xs : List Nat) (b c : Nat) (h : b < xs.length) :
    (bump xs b).getD c 0 = xs.getD c 0 + if c = b then 1 else 0 := by
  simp only [bump,List.getD_eq_getElem?_getD,List.getElem?_set,h]
  by_cases e : b = c
  · subst e; simp [h]
  · simp [e,Ne.symm e]

private theorem read (xs : List Std.U32) (v : alloc.vec.Vec Std.U32) (i : Std.Usize) (is : v.val = xs) (h : i.val < xs.length) :
    ∃ x, alloc.vec.Vec.index_usize v i = ok x ∧ x.val = (nats xs).getD i.val 0 ∧
      ∃ back : Std.U32 → alloc.vec.Vec Std.U32, alloc.vec.Vec.index_mut_usize v i = ok (x,back) ∧
        ∀ y, nats (back y).val = (nats xs).set i.val y.val := by
  subst is
  obtain ⟨x,run1,isX⟩ := Straight.result (alloc.vec.Vec.index_usize_spec v i h)
  obtain ⟨⟨z,back⟩,run2,isZ,isBack⟩ := Straight.result (alloc.vec.Vec.index_mut_usize_spec v i h)
  have same : z = x := by rw [isX]; exact isZ
  subst same
  refine ⟨z,run1,by rw [nats_get _ _ h,isX],back,run2,fun y => ?_⟩
  have isBack : back = fun y => v.set i y := isBack
  rw [isBack]; simp [nats,List.map_set]

/-- The coarse group of each item. -/
def ids (run : List Std.U32) (shift : Nat) : List Nat := run.map fun b => b.val / 2^shift

private theorem group_of (b shift : Std.U32) (small : shift.val < 32) :
    ∃ g : Std.Usize, g.val = b.val / 2^shift.val ∧ ∀ {α} (f : Std.Usize → Result α),
      (do let i ← b >>> shift; let i1 ← lift (UScalar.cast .Usize i); f i1) = f g ∧
      (do let i ← lift (Std.U32.wrapping_shr b shift); let i1 ← lift (UScalar.cast .Usize i); f i1) = f g := by
  have val : (⟨b.bv >>> shift.val⟩ : Std.U32).val = b.val / 2^shift.val := by
    show (b.bv >>> shift.val).toNat = _
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]; rfl
  refine ⟨UScalar.cast .Usize (⟨b.bv >>> shift.val⟩ : Std.U32),by rw [← val]; simp,fun f => ⟨?_,?_⟩⟩
  · rw [Straight.shrBy b shift small]; simp [lift]
  · rw [Straight.shrU32By b shift small]; simp [lift]

/-- A run's counts are its items in each group. -/
theorem counts_exact (run : Slice Std.U32) (shift : Std.U32) (groups : Std.Usize) (small : shift.val < 32)
    (inside : ∀ g ∈ ids run.val shift.val, g < groups.val) (few : run.val.length ≤ Std.U32.max) :
    ∃ v, group_counts run shift groups = ok v ∧ v.val.length = groups.val ∧
      ∀ g, (nats v.val).getD g 0 = (ids run.val shift.val).count g := by
  unfold group_counts
  obtain ⟨zero,make,isZero,_⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneU32 0#u32 groups rfl)
  simp only [make,bind_ok,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  suffices walk : ∀ (rest : List Std.U32) (n : Nat) (counts : alloc.vec.Vec Std.U32), run.val.drop n = rest →
      counts.val.length = groups.val → (∀ g, (nats counts.val).getD g 0 + rest.length ≤ Std.U32.max) →
      ∃ v, group_counts_loop ⟨run,n⟩ shift counts = ok v ∧ v.val.length = groups.val ∧
        ∀ g, (nats v.val).getD g 0 = (nats counts.val).getD g 0 + (ids rest shift.val).count g by
    have none (g : Nat) : (nats zero.val).getD g 0 = 0 := by
      rw [isZero]; simp only [nats,List.map_replicate,List.getD_eq_getElem?_getD,List.getElem?_replicate]; split <;> rfl
    obtain ⟨v,done_,len,is⟩ := walk run.val 0 zero (by simp) (by rw [isZero]; simp) (fun g => by rw [none]; simpa using few)
    exact ⟨v,done_,len,fun g => by rw [is g,none,Nat.zero_add]⟩
  unfold group_counts_loop
  intro rest
  induction rest with
  | nil =>
    intro n counts at_ len _
    refine ⟨counts,LoopRounds.last ?_,len,fun g => by simp [ids]⟩
    simp [group_counts_loop.body,LoopRounds.noItem run n at_]
  | cons b rest ih =>
    intro n counts at_ len room
    have mem : b ∈ run.val := List.mem_of_mem_drop (by rw [at_]; exact List.mem_cons_self)
    obtain ⟨g,isG,go⟩ := group_of b shift small
    have hg : g.val < counts.val.length := by
      rw [len,isG]; exact inside _ (List.mem_map.mpr ⟨b,mem,rfl⟩)
    obtain ⟨x,_,isX,back,run2,isBack⟩ := read counts.val counts g rfl hg
    have one := room g.val
    simp only [List.length_cons] at one room
    obtain ⟨y,add1,add2,isY⟩ := Straight.plus32 x 1#u32 (by rw [isX,show (1#u32 : Std.U32).val = 1 from rfl]; omega)
    have new : nats (back y).val = bump (nats counts.val) g.val := by rw [isBack,isY,isX]; rfl
    have wide : g.val < (nats counts.val).length := by simpa [nats] using hg
    obtain ⟨v,more,lenV,isV⟩ := ih (n+1) (back y) (by rw [← List.drop_drop,at_]; rfl)
      (by have := congrArg List.length new; simp only [nats,bump,List.length_map,List.length_set] at this; omega)
      (fun c => by rw [new,bump_get _ _ _ wide]; have := room c; split <;> omega)
    refine ⟨v,(LoopRounds.more ?_).trans more,lenV,fun c => ?_⟩
    · simp only [group_counts_loop.body,LoopRounds.item run n b rest at_,bind_ok]
      first
        | refine ((go _).1).trans ?_
        | refine ((go _).2).trans ?_
      simp [run2,add1,add2,lift]
    · rw [isV,new,bump_get _ _ _ wide,ids,ids,List.map_cons,List.count_cons,← isG]
      simp only [beq_iff_eq,eq_comm (a := g.val)]
      omega

/-! # Prefix sums -/

/-- The number in column `b` of row `p`. -/
def cell (rows : List (alloc.vec.Vec Std.U32)) (p b : Nat) : Nat := ((rows.map fun r => nats r.val).getD p []).getD b 0

/-- The sum of column `b` over the first `p` rows. -/
def above (f : Nat → Nat → Nat) (b : Nat) : Nat → Nat
  | 0 => 0
  | p+1 => above f b p + f p b

private theorem above_mono (f : Nat → Nat → Nat) (b : Nat) {p q : Nat} (h : p ≤ q) : above f b p ≤ above f b q := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

private theorem above_congr {f g : Nat → Nat → Nat} {b p : Nat} (h : ∀ q < p, f q b = g q b) : above f b p = above g b p := by
  induction p with
  | zero => rfl
  | succ p ih => rw [above,above,ih fun q hq => h q (by omega),h p (by omega)]

private theorem cell_get {rows : List (alloc.vec.Vec Std.U32)} {p : Nat} (h : p < rows.length) (b : Nat) :
    cell rows p b = (nats (rows[p]).val).getD b 0 := by
  simp [cell,List.getD_eq_getElem?_getD,h]

/-- `new` is `old` with each number of column `b` replaced by the sum of `at_` and the numbers above it. -/
structure Column (b at_ : Nat) (old new : List (alloc.vec.Vec Std.U32)) : Prop where
  rows : new.length = old.length
  widths : ∀ p (h : p < old.length), (new[p]'(by omega)).val.length = (old[p]).val.length
  cells : ∀ p < old.length, ∀ c, cell new p c = if c = b then at_ + above (cell old) b p else cell old p c

private theorem put (v : alloc.vec.Vec Std.U32) (b : Std.Usize) (x : Std.U32) : (v.set b x).val = v.val.set b.val x := by simp

private theorem inner (s : Slice (alloc.vec.Vec Std.U32)) (b : Std.Usize) (start : Std.U32)
    (wide : ∀ p (h : p < s.val.length), b.val < (s.val[p]).val.length)
    (room : start.val + above (cell s.val) b.val s.val.length ≤ Std.U32.max) (left : Nat) :
    ∀ (i : Nat) (at_ : Std.U32) (back : core.slice.iter.IterMut (alloc.vec.Vec Std.U32) → core.slice.iter.IterMut (alloc.vec.Vec Std.U32))
      (saved : List (alloc.vec.Vec Std.U32)),
      i + left = s.val.length → at_.val = start.val + above (cell s.val) b.val i → saved.length = i →
      (∀ t : core.slice.iter.IterMut (alloc.vec.Vec Std.U32), t.slice.val.length = s.val.length → (back t).slice.val = saved ++ t.slice.val.drop i) →
      (∀ p (_ : p < i) (_ : p < s.val.length) (_ : p < saved.length), ∃ x : Std.U32, x.val = start.val + above (cell s.val) b.val p ∧
        saved[p] = (s.val[p]).set b x) →
      ∃ last it fin, prefix_groups_loop0_loop0 ⟨s,i⟩ back at_ b = ok (last,it,fin) ∧
        last.val = start.val + above (cell s.val) b.val s.val.length ∧ Column b.val start.val s.val (fin it).slice.val := by
  induction left with
  | zero =>
    intro i at_ back saved len now size held done
    have over : ¬ i < s.len.val := by simp; omega
    refine ⟨at_,⟨s,i⟩,fun im => back im,?_,by rw [now]; congr 2,?_⟩
    · rw [prefix_groups_loop0_loop0,loop.eq_1]
      simp only [prefix_groups_loop0_loop0.body,core.slice.iter.IteratorIterMut.next,over,_root_.dite_false,uncurry,bind_ok,bind_tc_ok]
    · have all : (back ⟨s,i⟩).slice.val = saved := by
        rw [held ⟨s,i⟩ rfl]; simp only [List.drop_eq_nil_of_le (show s.val.length ≤ i by omega),List.append_nil]
      simp only [all]
      have row : ∀ p (h : p < s.val.length), ∃ x : Std.U32, x.val = start.val + above (cell s.val) b.val p ∧
          saved[p]'(by omega) = (s.val[p]).set b x := fun p h => done p (by omega) h (by omega)
      refine ⟨by omega,?_,?_⟩
      · intro p h
        obtain ⟨x,_,e⟩ := row p h
        rw [e]
        exact (congrArg List.length (put _ _ _)).trans List.length_set
      · intro p h c
        obtain ⟨x,xv,e⟩ := row p h
        have w := wide p h
        rw [cell_get (by omega),cell_get h,e,← xv,put]
        simp only [nats,List.map_set,List.getD_eq_getElem?_getD,List.getElem?_set,List.length_map,w]
        by_cases same : c = b.val
        · simp [same]
        · simp [same,Ne.symm same]
  | succ left ih =>
    intro i at_ back saved len now size held done
    have here : i < s.val.length := by omega
    have here' : i < s.len.val := by simp; omega
    have w := wide i here
    have cellv : cell s.val i b.val = ((s.val[i]).val[b.val]).val := by
      rw [cell_get here]; exact nats_get _ _ w
    have grow : above (cell s.val) b.val (i+1) ≤ above (cell s.val) b.val s.val.length := above_mono _ _ here
    rw [above,cellv] at grow
    obtain ⟨sum,a,a',sv⟩ := Straight.plus32 at_ ((s.val[i]).val[b.val]) (by omega)
    obtain ⟨y,ry,yv⟩ := Straight.result (alloc.vec.Vec.index_usize_spec s.val[i] b w)
    obtain ⟨⟨z,zb⟩,rz,zv,zbv⟩ := Straight.result (alloc.vec.Vec.index_mut_usize_spec s.val[i] b w)
    subst yv
    let new : alloc.vec.Vec Std.U32 := (s.val[i]).set b at_
    obtain ⟨last,it,fin,run,lv,col⟩ := ih (i+1) sum
      (fun im => back { im with slice := im.slice.setAtNat i new })
      (saved ++ [new]) (by omega) (by rw [sv,now,above,cellv]; omega) (by simp [size]) (by
        intro t ht
        rw [held _ (by simpa [Slice.setAtNat] using ht)]
        have e : (Slice.setAtNat t.slice i new).val = t.slice.val.set i new := by simp [Slice.setAtNat]
        simp only [e]
        rw [List.append_assoc]
        congr 1
        have : i < (t.slice.val.set i new).length := by simp; omega
        rw [List.drop_eq_getElem_cons this,List.drop_set]
        simp) (by
        intro p hp hs hb
        by_cases last : p < i
        · obtain ⟨x,xv,e⟩ := done p last hs (by omega)
          exact ⟨x,xv,by rw [List.getElem_append_left (by omega)]; exact e⟩
        · obtain rfl : p = i := by omega
          exact ⟨at_,now,by rw [List.getElem_append_right (by omega)]; simp only [size,Nat.sub_self,List.getElem_cons_zero]; rfl⟩)
    refine ⟨last,it,fin,?_,lv,col⟩
    rw [← run,prefix_groups_loop0_loop0,prefix_groups_loop0_loop0,loop.eq_1]
    have look : (⟨s,i⟩ : core.slice.iter.IterMut (alloc.vec.Vec Std.U32)).slice[i] = s.val[i] := rfl
    simp only [prefix_groups_loop0_loop0.body,core.slice.iter.IteratorIterMut.next,here',_root_.dite_true,uncurry,bind_ok,bind_tc_ok,
      look,alloc.vec.Vec.index_slice_index,alloc.vec.Vec.index_mut_slice_index,ry,rz,a,a',lift,zbv]
    rfl

/-- The sum of the first `b` columns over `rows` rows. -/
def base (f : Nat → Nat → Nat) (rows : Nat) : Nat → Nat
  | 0 => 0
  | b+1 => base f rows b + above f b rows

private theorem base_mono (f : Nat → Nat → Nat) (rows : Nat) {a b : Nat} (h : a ≤ b) : base f rows a ≤ base f rows b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

/-- The first `k` columns of `new` hold prefix sums, by column and then by row. The rest are as in `old`. -/
structure Filled (k : Nat) (old new : List (alloc.vec.Vec Std.U32)) : Prop where
  rows : new.length = old.length
  widths : ∀ p (h : p < old.length), (new[p]'(by omega)).val.length = (old[p]).val.length
  cells : ∀ p < old.length, ∀ c, cell new p c =
    if c < k then base (cell old) old.length c + above (cell old) c p else cell old p c

private theorem Filled.next {k : Nat} {old mid new : List (alloc.vec.Vec Std.U32)} (h : Filled k old mid)
    (col : Column k (base (cell old) old.length k) mid new) : Filled (k+1) old new := by
  have same : ∀ p < old.length, cell mid p k = cell old p k := fun p hp => by
    rw [h.cells p hp k]; simp
  refine ⟨by rw [col.rows,h.rows],fun p hp => ?_,fun p hp c => ?_⟩
  · rw [col.widths p (by rw [h.rows]; exact hp),h.widths p hp]
  · rw [col.cells p (by rw [h.rows]; exact hp) c]
    by_cases eq : c = k
    · subst eq
      rw [ite_eq_left rfl,ite_eq_left (Nat.lt_succ_self _),above_congr (fun q hq => same q (by omega))]
    · rw [ite_eq_right eq,h.cells p hp c]
      by_cases lt : c < k
      · rw [ite_eq_left lt,ite_eq_left (by omega)]
      · rw [ite_eq_right lt,ite_eq_right (by omega)]

private theorem outer (old : List (alloc.vec.Vec Std.U32)) (groups : Std.Usize)
    (wide : ∀ p (h : p < old.length), groups.val ≤ (old[p]).val.length)
    (room : base (cell old) old.length groups.val ≤ Std.U32.max) (left : Nat) :
    ∀ (k : Std.Usize) (at_ : Std.U32) (rows : Slice (alloc.vec.Vec Std.U32)) (ends : alloc.vec.Vec Std.Usize),
      k.val + left = groups.val → at_.val = base (cell old) old.length k.val → Filled k.val old rows.val →
      ends.val.map (·.val) = (List.range k.val).map (fun g => base (cell old) old.length (g+1)) →
      ∃ rows' ends', prefix_groups_loop0 ⟨k,groups⟩ rows ends at_ = ok (rows',ends') ∧ Filled groups.val old rows'.val ∧
        ends'.val.map (·.val) = (List.range groups.val).map (fun g => base (cell old) old.length (g+1)) := by
  induction left with
  | zero =>
    intro k at_ rows ends len now held list
    obtain rfl : k = groups := UScalar.eq_of_val_eq (by omega)
    refine ⟨rows,ends,?_,held,list⟩
    rw [prefix_groups_loop0,loop.eq_1]
    simp only [prefix_groups_loop0.body,LoopRounds.noNumber k k (Nat.lt_irrefl _),uncurry,bind_ok,bind_tc_ok]
  | succ left ih =>
    intro k at_ rows ends len now held list
    obtain ⟨j,jv,step⟩ := LoopRounds.number k groups (by omega)
    have count : ends.val.length = k.val := by simpa using congrArg List.length list
    have small := UScalar.hmax groups
    have same : ∀ q < old.length, cell rows.val q k.val = cell old q k.val := fun q hq => by
      rw [held.cells q hq k.val]; simp
    have total : above (cell rows.val) k.val rows.val.length = above (cell old) k.val old.length := by
      rw [held.rows]; exact above_congr same
    have next : base (cell old) old.length (k.val+1) ≤ base (cell old) old.length groups.val := base_mono _ _ (by omega)
    have unfold_ : base (cell old) old.length (k.val+1) = base (cell old) old.length k.val + above (cell old) k.val old.length := rfl
    obtain ⟨last,it,fin,run,lv,col⟩ := inner rows k at_ (by
        intro p h
        have h' : p < old.length := by rw [← held.rows]; exact h
        rw [held.widths p h']
        have := wide p h'
        omega) (by rw [total,now]; omega) rows.val.length 0 at_ (fun im => im) [] (by omega) rfl rfl
      (fun t _ => by simp) (fun p h => absurd h (by omega))
    rw [now] at col
    obtain ⟨ends1,push,pv⟩ := Straight.result (alloc.vec.Vec.push_spec ends (UScalar.cast .Usize last) (by scalar_tac))
    obtain ⟨rows',ends',more,ff,fl⟩ := ih j last (fin it).slice ends1 (by omega)
      (by rw [lv,total,now,jv,unfold_]) (by rw [jv]; exact held.next col) (by
        have wideLast : (UScalar.cast .Usize last : Std.Usize).val = last.val := by simp
        rw [pv,jv,List.range_succ,List.map_append,List.map_append,← list]
        simp only [List.map_cons,List.map_nil,wideLast,lv,total,now,unfold_])
    refine ⟨rows',ends',?_,ff,fl⟩
    rw [← more,prefix_groups_loop0,prefix_groups_loop0,loop.eq_1]
    simp only [prefix_groups_loop0.body,step,push,core.slice.Slice.iter_mut,run,uncurry,bind_ok,bind_tc_ok,lift]

/-- The counts turn into each run's first slot in each group: after the lower groups and the earlier runs. The ends of the
groups go to `group_ends`. -/
theorem prefixes_exact (rows : Slice (alloc.vec.Vec Std.U32)) (groups : Std.Usize) (ends : alloc.vec.Vec Std.Usize) (empty : ends.val = [])
    (wide : ∀ p (h : p < rows.val.length), groups.val ≤ (rows.val[p]).val.length)
    (room : base (cell rows.val) rows.val.length groups.val ≤ Std.U32.max) :
    ∃ rows' ends', prefix_groups rows groups ends = ok (rows',ends') ∧ Filled groups.val rows.val rows'.val ∧
      ends'.val.map (·.val) = (List.range groups.val).map (fun g => base (cell rows.val) rows.val.length (g+1)) :=
  outer rows.val groups wide room groups.val 0#usize 0#u32 rows ends (by simp) rfl
    ⟨rfl,fun _ _ => rfl,fun _ _ _ => by simp⟩ (by rw [empty]; rfl)

/-! # Scattering -/

/-- What a run writes from these cursors, as pairs of a slot and a position. -/
def writes : List Nat → List Nat → Nat → List (Nat × Nat)
  | _, [], _ => []
  | cursors, g :: gs, start => (cursors.getD g 0,start) :: writes (bump cursors g) gs (start+1)

/-- Cursors past the lower groups and the earlier items of their own give the slots of the stable sort. -/
theorem writes_slot (gs front back : List Nat) (cursors : List Nat) (inside : ∀ g ∈ gs, g < cursors.length)
    (at_ : ∀ g ∈ gs, cursors.getD g 0 = below (front ++ gs ++ back) g + front.count g) :
    writes cursors gs front.length =
      (List.range gs.length).map fun i => (slot (front ++ gs ++ back) (front.length + i),front.length + i) := by
  induction gs generalizing front cursors with
  | nil => rfl
  | cons g gs ih =>
    have wide := inside g List.mem_cons_self
    have join : front ++ [g] ++ gs ++ back = front ++ g :: gs ++ back := by simp
    have next := ih (front ++ [g]) (bump cursors g) (fun c hc => by rw [bump,List.length_set]; exact inside c (List.mem_cons_of_mem _ hc))
      (fun c hc => by
        rw [bump_get _ _ _ wide,at_ c (List.mem_cons_of_mem _ hc),join,List.count_append,List.count_singleton]
        simp only [beq_iff_eq,eq_comm (a := g)]; omega)
    have len : (front ++ [g]).length = front.length + 1 := by simp
    rw [len,join] at next
    have here : (front ++ g :: gs ++ back).getD front.length 0 = g := by simp [List.getD_eq_getElem?_getD]
    have cut : (front ++ g :: gs ++ back).take front.length = front := by rw [List.append_assoc,List.take_left' rfl]
    rw [writes,next,List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map]
    refine congrArg₂ _ ?_ (List.map_congr_left fun i _ => ?_)
    · rw [Nat.add_zero,slot,here,cut,at_ g List.mem_cons_self]
    · simp only [Function.comp,Nat.add_assoc,Nat.add_comm 1 i]

private theorem slice_read (v : Slice Std.U32) (i : Std.Usize) (h : i.val < v.val.length) :
    ∃ x back, Slice.index_mut_usize v i = ok (x,back) ∧ x.val = (nats v.val).getD i.val 0 ∧
      ∀ y : Std.U32, nats (back y).val = (nats v.val).set i.val y.val := by
  obtain ⟨⟨z,back⟩,run,isZ,isBack⟩ := Straight.result (Slice.index_mut_usize_spec v i h)
  have isBack : back = fun y => v.set i y := isBack
  have isZ : z = v.val[i.val] := isZ
  exact ⟨z,back,run,by rw [isZ,nats_get _ _ h],fun y => by rw [isBack]; simp [nats,List.map_set]⟩

/-- A run hands each of its positions to `write` with the slot at the cursor of its group, for any `write`. -/
theorem scatter_exact {W : Type} (inst : core.ops.function.FnMut W (Std.Usize × Std.U32) Unit) (step : W → Nat × Nat → W)
    (law : ∀ w s p, inst.call_mut w (s,p) = ok ((),step w (s.val,p.val)))
    (run : Slice Std.U32) (cursor : Slice Std.U32) (shift : Std.U32) (start : Std.Usize) (w : W) (small : shift.val < 32)
    (inside : ∀ g ∈ ids run.val shift.val, g < cursor.val.length)
    (room : ∀ g, (nats cursor.val).getD g 0 + (ids run.val shift.val).count g ≤ Std.U32.max)
    (few : start.val + run.val.length ≤ Std.U32.max) :
    ∃ last, scatter_run inst run cursor shift start w =
      ok (last,(writes (nats cursor.val) (ids run.val shift.val) start.val).foldl step w) := by
  unfold scatter_run
  have begin_ : core.iter.traits.iterator.Iterator.enumerate.trait_default (core.iter.traits.iterator.IteratorSliceIter Std.U32)
      ⟨run,0⟩ = ok ⟨⟨run,0⟩,0#usize⟩ := rfl
  simp only [core.slice.Slice.iter,bind_ok,begin_]
  unfold scatter_run_loop
  suffices walk : ∀ (rest : List Std.U32) (n : Std.Usize) (cursor : Slice Std.U32) (w : W), run.val.drop n.val = rest →
      (∀ g ∈ ids rest shift.val, g < cursor.val.length) →
      (∀ g, (nats cursor.val).getD g 0 + (ids rest shift.val).count g ≤ Std.U32.max) → start.val + n.val + rest.length ≤ Std.U32.max →
      ∃ last, loop (fun (iter,cursor,write) => scatter_run_loop.body inst shift start iter cursor write) (⟨⟨run,n.val⟩,n⟩,cursor,w) =
        ok (last,(writes (nats cursor.val) (ids rest shift.val) (start.val + n.val)).foldl step w) by
    exact walk run.val 0#usize cursor w (by simp) inside room (by simpa using few)
  intro rest
  induction rest with
  | nil =>
    intro n cursor w at_ _ _ _
    exact ⟨cursor,LoopRounds.last (by
      simp [scatter_run_loop.body,core.iter.adapters.enumerate.IteratorEnumerate.next,LoopRounds.noItem run n.val at_,writes,ids])⟩
  | cons b rest ih =>
    intro n cursor w at_ inside room few
    obtain ⟨g,isG,go⟩ := group_of b shift small
    have head : ids (b :: rest) shift.val = g.val :: ids rest shift.val := by rw [isG]; rfl
    rw [head] at inside room ⊢
    simp only [List.length_cons] at few
    have hg := inside g.val List.mem_cons_self
    obtain ⟨x,back,read_,isX,isBack⟩ := slice_read cursor g hg
    have one := room g.val
    rw [List.count_cons_self] at one
    obtain ⟨y,add1,add2,isY⟩ := Straight.plus32 x 1#u32 (by rw [isX,show (1#u32 : Std.U32).val = 1 from rfl]; omega)
    have top : Std.U32.max ≤ Std.Usize.max := by scalar_tac
    obtain ⟨i,sum1,sum2,isI⟩ := Straight.plusSize start n (by omega)
    obtain ⟨n',next1,next2,isN⟩ := Straight.plusSize n 1#usize (by rw [show (1#usize : Std.Usize).val = 1 from rfl]; omega)
    have isN : n'.val = n.val + 1 := isN
    have new : nats (back y).val = bump (nats cursor.val) g.val := by rw [isBack,isY,isX]; rfl
    have wide : g.val < (nats cursor.val).length := by simpa [nats] using hg
    have same : (back y).val.length = cursor.val.length := by
      have := congrArg List.length new; simpa [nats,bump] using this
    have slotV : (UScalar.cast .Usize x : Std.Usize).val = x.val := by simp
    have posV : (UScalar.cast .U32 i : Std.U32).val = start.val + n.val := by
      rw [← isI]; simp only [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by rw [isI]; scalar_tac)
    obtain ⟨last,more⟩ := ih n' (back y) (step w (x.val,start.val + n.val)) (by rw [isN,← List.drop_drop,at_]; rfl)
      (fun c hc => by rw [same]; exact inside c (List.mem_cons_of_mem _ hc))
      (fun c => by
        rw [new,bump_get _ _ _ wide]; have := room c; rw [List.count_cons] at this
        simp only [beq_iff_eq,eq_comm (a := g.val)] at this; omega) (by omega)
    refine ⟨last,(LoopRounds.more ?_).trans (more.trans ?_)⟩
    · have call := law w (UScalar.cast .Usize x) (UScalar.cast .U32 i)
      rw [slotV,posV] at call
      have look : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter Std.U32)
          ⟨⟨run,n.val⟩,n⟩ = ok (some (n,b),⟨⟨run,n'.val⟩,n'⟩) := by
        simp [core.iter.adapters.enumerate.IteratorEnumerate.next,LoopRounds.item run n.val b rest at_,next1,isN]
      simp only [scatter_run_loop.body,look,bind_ok]
      first
        | refine ((go _).1).trans ?_
        | refine ((go _).2).trans ?_
      simp [read_,sum1,sum2,call,add1,add2,lift]
    · rw [writes,List.foldl_cons,new,isX,isN,Nat.add_assoc]

/-! # The low bits -/

/-- Writes in order, as pairs of a slot and a value. -/
def store (out : List Nat) (ws : List (Nat × Nat)) : List Nat := ws.foldl (fun out w => out.set w.1 w.2) out

/-- The low part of each listed item's bucket. -/
def low (buckets : List Std.U32) (floor : Nat) (positions : List Std.U32) : List Nat :=
  positions.map fun p => (nats buckets).getD p.val 0 - floor

/-- What `fine_order` may assume of the positions it gets: they are items of its group. -/
structure InGroup (buckets : List Std.U32) (floor width : Nat) (positions : List Std.U32) : Prop where
  known : ∀ p ∈ positions, p.val < buckets.length
  low : ∀ p ∈ positions, floor ≤ (nats buckets).getD p.val 0 ∧ (nats buckets).getD p.val 0 - floor < width

private theorem bucket_low (buckets : Slice Std.U32) (floor : Std.U32) (p : Std.U32) (h : p.val < buckets.val.length)
    (above_ : floor.val ≤ (nats buckets.val).getD p.val 0) :
    ∃ k : Std.Usize, k.val = (nats buckets.val).getD p.val 0 - floor.val ∧ ∀ {α} (f : Std.Usize → Result α),
      (do let i ← lift (UScalar.cast .Usize p); let i1 ← Slice.index_usize buckets i; let i2 ← i1 - floor
          let i3 ← lift (UScalar.cast .Usize i2); f i3) = f k ∧
      (do let i ← lift (UScalar.cast .Usize p); let i1 ← Slice.index_usize buckets i; let i2 ← lift (Std.U32.wrapping_sub i1 floor)
          let i3 ← lift (UScalar.cast .Usize i2); f i3) = f k := by
  have wide : (UScalar.cast .Usize p : Std.Usize).val = p.val := by simp
  obtain ⟨x,read_,isX⟩ := Straight.result (Slice.index_usize_spec buckets (UScalar.cast .Usize p) (by rw [wide]; exact h))
  have isX : x.val = (nats buckets.val).getD p.val 0 := by rw [nats_get _ _ h,isX]; simp only [wide]
  obtain ⟨d,sub1,sub2,isD⟩ := Straight.minus32 x floor (by rw [isX]; exact above_)
  exact ⟨UScalar.cast .Usize d,by simp [isD,isX],fun f => ⟨by simp [read_,sub1,lift],by simp [read_,sub2,lift]⟩⟩

/-- A group's positions are put in the slots of a stable sort by the low part. -/
theorem fine_exact (positions buckets : Slice Std.U32) (group : Std.Usize) (shift : Std.U32) (small : shift.val < 32)
    (high : group.val * 2^shift.val ≤ Std.U32.max) (few : positions.val.length ≤ Std.U32.max)
    (own : InGroup buckets.val (group.val * 2^shift.val) (2^shift.val) positions.val) :
    let keys := low buckets.val (group.val * 2^shift.val) positions.val
    ∃ out, fine_order positions buckets group shift = ok out ∧
      nats out.val = store (nats positions.val)
        ((List.range keys.length).map fun m => (slot keys m,(nats positions.val).getD m 0)) := by
  intro keys
  have two : 2^shift.val ≤ 2^31 := Nat.pow_le_pow_right (by decide) (by omega)
  have cap : Std.U32.max = 2^32 - 1 := by scalar_tac
  have groupV : (UScalar.cast .U32 group : Std.U32).val = group.val := by
    simp only [UScalar.cast_val_eq]
    refine Nat.mod_eq_of_lt ?_
    have : group.val ≤ group.val * 2^shift.val := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    have : 2^UScalarTy.U32.numBits = 2^32 := rfl
    omega
  have floorV : ∃ floor : Std.U32, floor.val = group.val * 2^shift.val ∧ (UScalar.cast .U32 group : Std.U32) <<< shift = ok floor ∧
      Std.U32.wrapping_shl (UScalar.cast .U32 group) shift = floor := by
    refine ⟨⟨(UScalar.cast .U32 group : Std.U32).bv <<< shift.val⟩,?_,Straight.shlBy _ _ small,
      (UScalar.eq_equiv_bv_eq _ _).mpr (congrArg (UScalar.cast .U32 group : Std.U32).bv.shiftLeft (Nat.mod_eq_of_lt small))⟩
    show ((UScalar.cast .U32 group : Std.U32).bv <<< shift.val).toNat = _
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
    show (UScalar.cast .U32 group : Std.U32).val * 2^shift.val % _ = _
    rw [groupV]
    refine Nat.mod_eq_of_lt ?_
    have : 2^UScalarTy.U32.numBits = 2^32 := rfl
    omega
  obtain ⟨floor,isFloor,fl1,fl2⟩ := floorV
  have bits32 : 32 ≤ System.Platform.numBits := by rcases System.Platform.numBits_eq with h | h <;> omega
  have widthV : ∃ width : Std.Usize, width.val = 2^shift.val ∧ (1#usize : Std.Usize) <<< shift = ok width ∧
      Std.Usize.wrapping_shl 1#usize shift = width := by
    have ok_ : shift.val < UScalarTy.Usize.numBits := by show shift.val < System.Platform.numBits; omega
    refine ⟨⟨(1#usize : Std.Usize).bv <<< shift.val⟩,?_,Straight.shlBy _ _ ok_,
      (UScalar.eq_equiv_bv_eq _ _).mpr (congrArg (1#usize : Std.Usize).bv.shiftLeft (Nat.mod_eq_of_lt ok_))⟩
    show ((1#usize : Std.Usize).bv <<< shift.val).toNat = _
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
    show (1#usize : Std.Usize).val * 2^shift.val % _ = _
    rw [show (1#usize : Std.Usize).val = 1 from rfl,Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) ok_)
  obtain ⟨width,isWidth,wi1,wi2⟩ := widthV
  have top : Std.U32.max ≤ Std.Usize.max := by scalar_tac
  obtain ⟨len,add1,add2,isLen⟩ := Straight.plusSize width 1#usize (by rw [isWidth,show (1#usize : Std.Usize).val = 1 from rfl]; omega)
  have isLen : len.val = 2^shift.val + 1 := by rw [isLen,isWidth]; rfl
  obtain ⟨zero,make,isZero,_⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneU32 0#u32 len rfl)
  have none_ (g : Nat) : (nats zero.val).getD g 0 = 0 := by
    rw [isZero]; simp only [nats,List.map_replicate,List.getD_eq_getElem?_getD,List.getElem?_replicate]; split <;> rfl
  have keyed (p : Std.U32) : (nats buckets.val).getD p.val 0 - group.val * 2^shift.val = (nats buckets.val).getD p.val 0 - floor.val := by
    rw [isFloor]
  -- Counting, one place up.
  have count : ∀ (rest : List Std.U32) (n : Nat) (starts : alloc.vec.Vec Std.U32), positions.val.drop n = rest →
      starts.val.length = len.val → (∀ g, (nats starts.val).getD g 0 + rest.length ≤ Std.U32.max) →
      ∃ v, fine_order_loop0 ⟨positions,n⟩ buckets floor starts = ok v ∧ v.val.length = len.val ∧
        (nats v.val).getD 0 0 = (nats starts.val).getD 0 0 ∧
        ∀ g, (nats v.val).getD (g+1) 0 = (nats starts.val).getD (g+1) 0 + (low buckets.val floor.val rest).count g := by
    unfold fine_order_loop0
    intro rest
    induction rest with
    | nil =>
      intro n starts at_ len _
      exact ⟨starts,LoopRounds.last (by simp [fine_order_loop0.body,LoopRounds.noItem positions n at_]),len,rfl,fun g => by simp [low]⟩
    | cons p rest ih =>
      intro n starts at_ lenS room
      have mem : p ∈ positions.val := List.mem_of_mem_drop (by rw [at_]; exact List.mem_cons_self)
      obtain ⟨least,most⟩ := own.low p mem
      rw [← isFloor] at least most
      obtain ⟨k,isK,go⟩ := bucket_low buckets floor p (own.known p mem) least
      obtain ⟨j,up1,up2,isJ⟩ := Straight.plusSize k 1#usize (by rw [isK,show (1#usize : Std.Usize).val = 1 from rfl]; omega)
      have isJ : j.val = k.val + 1 := isJ
      have hj : j.val < starts.val.length := by rw [lenS,isLen,isJ,isK]; omega
      obtain ⟨x,_,isX,back,read_,isBack⟩ := read starts.val starts j rfl hj
      have one := room j.val
      simp only [List.length_cons] at one room
      obtain ⟨y,inc1,inc2,isY⟩ := Straight.plus32 x 1#u32 (by rw [isX,show (1#u32 : Std.U32).val = 1 from rfl]; omega)
      have new : nats (back y).val = bump (nats starts.val) j.val := by rw [isBack,isY,isX]; rfl
      have wide : j.val < (nats starts.val).length := by simpa [nats] using hj
      obtain ⟨v,more,lenV,zeroV,isV⟩ := ih (n+1) (back y) (by rw [← List.drop_drop,at_]; rfl)
        (by have := congrArg List.length new; simp only [nats,bump,List.length_map,List.length_set] at this; omega)
        (fun c => by rw [new,bump_get _ _ _ wide]; have := room c; split <;> omega)
      refine ⟨v,(LoopRounds.more ?_).trans more,lenV,?_,fun c => ?_⟩
      · simp only [fine_order_loop0.body,LoopRounds.item positions n p rest at_,bind_ok]
        first
          | refine ((go _).1).trans ?_
          | refine ((go _).2).trans ?_
        simp [up1,up2,read_,inc1,inc2,lift]
      · rw [zeroV,new,bump_get _ _ _ wide,ite_eq_right (by omega)]; rfl
      · rw [isV,new,bump_get _ _ _ wide,low,low,List.map_cons,List.count_cons,← isK]
        simp only [beq_iff_eq,isJ,Nat.add_right_cancel_iff,eq_comm (a := k.val)]
        omega
  have few' : ∀ g, below keys g ≤ Std.U32.max := fun g =>
    Nat.le_trans List.countP_le_length (by simp only [keys,low,List.length_map]; exact few)
  -- Prefix sums.
  have sums : ∀ (left : Nat) (k : Std.Usize) (starts : alloc.vec.Vec Std.U32), k.val + left = len.val → 1 ≤ k.val →
      starts.val.length = len.val →
      (∀ g < len.val, (nats starts.val).getD g 0 = if g < k.val then below keys g else keys.count (g-1)) →
      ∃ v, fine_order_loop1 ⟨k,len⟩ starts = ok v ∧ v.val.length = len.val ∧
        ∀ g < len.val, (nats v.val).getD g 0 = below keys g := by
    unfold fine_order_loop1
    intro left
    induction left with
    | zero =>
      intro k starts at_ _ lenS held
      exact ⟨starts,LoopRounds.last (by simp [fine_order_loop1.body,LoopRounds.noNumber k len (by omega)]),lenS,
        fun g hg => by rw [held g hg,ite_eq_left (by omega)]⟩
    | succ left ih =>
      intro k starts at_ first_ lenS held
      obtain ⟨j,isJ,number⟩ := LoopRounds.number k len (by omega)
      obtain ⟨i,down1,down2,isI⟩ := Straight.minusSize k 1#usize first_
      have isI : i.val = k.val - 1 := isI
      obtain ⟨a,readA,isA,_⟩ := read starts.val starts i rfl (by omega)
      obtain ⟨x,_,isX,back,readX,isBack⟩ := read starts.val starts k rfl (by omega)
      rw [held _ (by omega),ite_eq_left (by omega),isI] at isA
      rw [held _ (by omega),ite_eq_right (Nat.lt_irrefl _)] at isX
      have both : below keys k.val = below keys (k.val-1) + keys.count (k.val-1) := by
        have := below_succ keys (k.val-1); rwa [Nat.sub_add_cancel first_] at this
      obtain ⟨y,sum1,sum2,isY⟩ := Straight.plus32 x a (by rw [isX,isA]; have := few' k.val; omega)
      have wide : k.val < (nats starts.val).length := by simp only [nats,List.length_map]; omega
      obtain ⟨v,more,lenV,isV⟩ := ih j (back y) (by omega) (by omega)
        (by have := congrArg List.length (isBack y); simp only [nats,List.length_map,List.length_set] at this; omega) (fun g hg => by
          rw [isBack]
          simp only [List.getD_eq_getElem?_getD,List.getElem?_set,wide,ite_true]
          by_cases e : k.val = g
          · subst e; rw [ite_eq_left rfl,ite_eq_left (by omega)]; simp only [Option.getD_some]; omega
          · rw [ite_eq_right e,← List.getD_eq_getElem?_getD,held g hg]
            by_cases lt : g < k.val
            · rw [ite_eq_left lt,ite_eq_left (by omega)]
            · rw [ite_eq_right lt,ite_eq_right (by omega)])
      refine ⟨v,(LoopRounds.more ?_).trans more,lenV,isV⟩
      simp [fine_order_loop1.body,number,down1,down2,readA,readX,sum1,sum2,lift]
  -- Placing.
  have place : ∀ (rest front : List Std.U32) (iter : alloc.vec.into_iter.IntoIter Std.U32) (out : Slice Std.U32) (starts : alloc.vec.Vec Std.U32),
      iter.val = rest → positions.val = front ++ rest → out.val.length = positions.val.length → starts.val.length = len.val →
      (∀ g < 2^shift.val, (nats starts.val).getD g 0 = below keys g + (keys.take front.length).count g) →
      ∃ v, fine_order_loop2 iter out buckets floor starts = ok v ∧
        nats v.val = store (nats out.val)
          ((List.range rest.length).map fun m => (slot keys (front.length + m),(nats positions.val).getD (front.length + m) 0)) := by
    unfold fine_order_loop2
    intro rest
    induction rest with
    | nil =>
      intro front iter out starts at_ _ _ _ _
      have stop : alloc.vec.into_iter.IteratorIntoIter.next iter = ok (none,iter) := by
        unfold alloc.vec.into_iter.IteratorIntoIter.next; split <;> simp_all
      exact ⟨out,LoopRounds.last (by simp [fine_order_loop2.body,stop]),rfl⟩
    | cons p rest ih =>
      intro front iter out starts at_ all lenO lenS held
      obtain ⟨iter',step,isIter⟩ : ∃ iter' : alloc.vec.into_iter.IntoIter Std.U32,
          alloc.vec.into_iter.IteratorIntoIter.next iter = ok (some p,iter') ∧ iter'.val = rest := by
        unfold alloc.vec.into_iter.IteratorIntoIter.next
        split
        · simp_all
        · rename_i x xs e
          rw [at_] at e
          obtain ⟨rfl,rfl⟩ := List.cons.inj e
          exact ⟨_,rfl,alloc.vec.Vec.from_val _ _⟩
      have mem : p ∈ positions.val := by rw [all]; simp
      obtain ⟨least,most⟩ := own.low p mem
      rw [← isFloor] at least most
      obtain ⟨k,isK,go⟩ := bucket_low buckets floor p (own.known p mem) least
      have hk : k.val < starts.val.length := by rw [lenS,isLen,isK]; omega
      have whole : keys = low buckets.val floor.val front ++ k.val :: low buckets.val floor.val rest := by
        simp only [keys,all,low,List.map_append,List.map_cons,← isFloor,isK]
      have lenF : (low buckets.val floor.val front).length = front.length := by simp [low]
      have cut : keys.take front.length = low buckets.val floor.val front := by rw [whole,List.take_left' lenF]
      have here : keys.getD front.length 0 = k.val := by
        rw [whole,List.getD_eq_getElem?_getD,← lenF,List.getElem?_append_right (Nat.le_refl _)]; simp
      have lenP : positions.val.length = front.length + (rest.length + 1) := by rw [all]; simp
      have lenK : keys.length = positions.val.length := by simp [keys,low]
      have mine : slot keys front.length = below keys k.val + (keys.take front.length).count k.val := by rw [slot,here]
      have slotLt : slot keys front.length < positions.val.length := by
        have := (slots_perm keys).mem_iff.mp (List.mem_map_of_mem (List.mem_range.mpr (show front.length < keys.length by omega)))
        rw [List.mem_range] at this; omega
      obtain ⟨x,_,isX,back,readX,isBack⟩ := read starts.val starts k rfl hk
      rw [held _ (by rw [isK]; exact most),← mine] at isX
      have wideX : (UScalar.cast .Usize x : Std.Usize).val = x.val := by simp
      obtain ⟨out',put_,isOut⟩ := Straight.result (Slice.update_spec out (UScalar.cast .Usize x) p (by
        show (UScalar.cast .Usize x : Std.Usize).val < out.val.length; rw [wideX,isX,lenO]; exact slotLt))
      have isOut : nats out'.val = (nats out.val).set x.val p.val := by rw [isOut]; simp [nats,List.map_set]
      obtain ⟨y,inc1,inc2,isY⟩ := Straight.plus32 x 1#u32 (by rw [isX,show (1#u32 : Std.U32).val = 1 from rfl]; omega)
      have isY : y.val = slot keys front.length + 1 := by rw [isY,isX]; rfl
      have wide : k.val < (nats starts.val).length := by simpa [nats] using hk
      have grown : keys.take (front.length+1) = low buckets.val floor.val front ++ [k.val] := by
        rw [whole,← lenF,List.take_length_add_append]; simp
      obtain ⟨v,more,isV⟩ := ih (front ++ [p]) iter' out' (back y) isIter (by rw [all]; simp)
        (by have := congrArg List.length isOut; simp only [nats,List.length_map,List.length_set] at this; omega)
        (by have := congrArg List.length (isBack y); simp only [nats,List.length_map,List.length_set] at this; omega) (fun g hg => by
          rw [isBack,List.length_append,List.length_singleton,grown,List.count_append,List.count_singleton,← cut]
          simp only [List.getD_eq_getElem?_getD,List.getElem?_set,wide,ite_true,beq_iff_eq]
          by_cases e : k.val = g
          · subst e; simp only [ite_true,Option.getD_some]; rw [isY,mine]; omega
          · rw [ite_eq_right e,ite_eq_right e,← List.getD_eq_getElem?_getD,held g hg]; omega)
      refine ⟨v,(LoopRounds.more ?_).trans more,?_⟩
      · simp only [fine_order_loop2.body,step,bind_ok]
        first
          | refine ((go _).1).trans ?_
          | refine ((go _).2).trans ?_
        simp [readX,put_,inc1,inc2,lift]
      · have value : (nats positions.val).getD front.length 0 = p.val := by
          rw [all]; simp [nats,List.getD_eq_getElem?_getD]
        rw [isV,List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map,store,store,List.foldl_cons,Nat.add_zero,value,isOut,isX]
        congr 1
        refine List.map_congr_left fun m _ => ?_
        simp only [Function.comp,List.length_append,List.length_singleton,Nat.add_assoc,Nat.add_comm 1 m]
  have lenR : (low buckets.val floor.val positions.val).length = positions.val.length := by simp [low]
  have sameK : low buckets.val floor.val positions.val = keys := by simp only [keys,isFloor]
  obtain ⟨c,run1,lenC,zeroC,isC⟩ := count positions.val 0 zero (by simp) (by rw [isZero]; simp) (fun g => by rw [none_]; simpa using few)
  rw [none_] at zeroC
  have most : 1 ≤ len.val := by omega
  obtain ⟨d,run2,lenD,isD⟩ := sums (len.val-1) 1#usize c (by show 1 + _ = _; omega) (Nat.le_refl _) lenC (fun g hg => by
    cases g with
    | zero => rw [zeroC,ite_eq_left (show 0 < (1#usize : Std.Usize).val from Nat.one_pos)]; simp [below]
    | succ g => rw [isC,none_,Nat.zero_add,sameK,ite_eq_right (show ¬ g+1 < (1#usize : Std.Usize).val from by show ¬ g+1 < 1; omega)]; rfl)
  obtain ⟨old,copy,isOld⟩ := Straight.result (alloc.slice.Slice.to_vec_spec core.clone.CloneU32 positions (fun _ _ => rfl))
  obtain ⟨v,run3,isV⟩ := place positions.val [] old positions d (by rw [isOld]; rfl) rfl rfl lenD
    (fun g hg => by rw [isD g (by omega)]; simp)
  refine ⟨v,?_,by rw [isV,← lenR,sameK]; simp⟩
  unfold fine_order
  have size_ : alloc.vec.Vec.len c = len := UScalar.eq_of_val_eq (by simpa using lenC)
  simp only [fl1,fl2,wi1,wi2,add1,add2,make,lift,bind_ok,core.slice.Slice.iter,run1,size_,run2,copy,alloc.vec.IntoIteratorVec.into_iter]
  exact (Straight.pass rfl _).trans run3

/-! # Both passes -/

private theorem above_count (rows : List (List Nat)) (f : Nat → Nat → Nat) (b p : Nat) (le : p ≤ rows.length)
    (h : ∀ q (hq : q < rows.length), f q b = (rows[q]).count b) : above f b p = (rows.take p).flatten.count b := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [above,ih (by omega),h p (by omega),List.take_succ_eq_append_getElem (by omega),List.flatten_append,List.count_append]
    simp

private theorem base_below (rows : List (List Nat)) (f : Nat → Nat → Nat) (b : Nat)
    (h : ∀ c < b, ∀ q (hq : q < rows.length), f q c = (rows[q]).count c) : base f rows.length b = below rows.flatten b := by
  induction b with
  | zero => exact (List.countP_eq_zero.mpr (by simp)).symm
  | succ b ih =>
    rw [base,below_succ,ih (fun c hc => h c (by omega)),above_count rows f b _ (Nat.le_refl _) (h b (by omega)),List.take_length]

/-- All items of these runs. -/
def items (runs : List (Slice Std.U32)) : List Std.U32 := (runs.map (·.val)).flatten

/-- Count each run and take prefix sums. Then each run writes its positions to their slots in the stable sort by group,
whichever run goes first. By `slots_perm` the runs together fill each slot once. -/
theorem coarse_exact {W : Type} (inst : core.ops.function.FnMut W (Std.Usize × Std.U32) Unit) (step : W → Nat × Nat → W)
    (law : ∀ w s p, inst.call_mut w (s,p) = ok ((),step w (s.val,p.val)))
    (runs : List (Slice Std.U32)) (shift : Std.U32) (groups : Std.Usize) (small : shift.val < 32)
    (inside : ∀ run ∈ runs, ∀ g ∈ ids run.val shift.val, g < groups.val) (few : (items runs).length ≤ Std.U32.max)
    (counts : Slice (alloc.vec.Vec Std.U32)) (all : counts.val.length = runs.length)
    (counted : ∀ p (h : p < runs.length), group_counts runs[p] shift groups = ok (counts.val[p]'(by omega)))
    (ends : alloc.vec.Vec Std.Usize) (empty : ends.val = []) :
    let gs := ids (items runs) shift.val
    ∃ cursors ends', prefix_groups counts groups ends = ok (cursors,ends') ∧
      ends'.val.map (·.val) = (List.range groups.val).map (fun g => below gs (g+1)) ∧
      ∃ same : cursors.val.length = runs.length, ∀ p (h : p < runs.length) (start : Std.Usize) (w : W),
        start.val = (items (runs.take p)).length →
        ∃ last, scatter_run inst runs[p] (cursors.val[p]'(by omega)).slice shift start w = ok (last,
          ((List.range (runs[p]).val.length).map fun i => (slot gs (start.val + i),start.val + i)).foldl step w) := by
  intro gs
  let rows : List (List Nat) := runs.map fun run => ids run.val shift.val
  have flat (rs : List (Slice Std.U32)) : ids (items rs) shift.val = (rs.map fun run => ids run.val shift.val).flatten := by
    induction rs with
    | nil => rfl
    | cons r rs ih => simp only [items,ids,List.map_cons,List.flatten_cons,List.map_append] at *; rw [ih]
  have whole : gs = rows.flatten := flat runs
  have lenG : gs.length = (items runs).length := by simp [gs,ids]
  have part : ∀ p (h : p < runs.length), (runs[p]).val.length ≤ (items runs).length := fun p h =>
    (List.sublist_flatten_of_mem (List.mem_map_of_mem (List.getElem_mem h))).length_le
  have columns : ∀ p (h : p < runs.length), (counts.val[p]'(by omega)).val.length = groups.val ∧
      ∀ g, cell counts.val p g = (rows[p]'(by simpa [rows] using h)).count g := by
    intro p h
    obtain ⟨v,run,len,is⟩ := counts_exact runs[p] shift groups small (inside _ (List.getElem_mem h)) (Nat.le_trans (part p h) few)
    rw [counted p h] at run
    have run : counts.val[p]'(by omega) = v := by simpa using run
    exact ⟨by rw [run]; exact len,fun g => by rw [cell_get (by omega),run,is]; simp [rows]⟩
  have lenR : rows.length = counts.val.length := by simp [rows,all]
  have cells : ∀ b, ∀ q (hq : q < rows.length), cell counts.val q b = (rows[q]).count b := fun b q hq =>
    (columns q (by simpa [rows] using hq)).2 b
  have sums : ∀ b, base (cell counts.val) counts.val.length b = below gs b := fun b => by
    rw [whole,← lenR]; exact base_below rows _ b fun c _ => cells c
  have most : ∀ b, below gs b ≤ (items runs).length := fun b => Nat.le_trans List.countP_le_length (Nat.le_of_eq lenG)
  obtain ⟨cursors,ends',run,held,list⟩ := prefixes_exact counts groups ends empty (fun p h => by rw [(columns p (by omega)).1])
    (by rw [sums]; exact Nat.le_trans (most _) few)
  refine ⟨cursors,ends',run,by rw [list]; exact List.map_congr_left fun g _ => sums (g+1),by rw [held.rows,all],?_⟩
  intro p h start w isStart
  have before : (ids (items (runs.take p)) shift.val).length = start.val := by rw [isStart]; simp [ids]
  have around : ids (items (runs.take p)) shift.val ++ ids (runs[p]).val shift.val ++ ids (items (runs.drop (p+1))) shift.val = gs := by
    rw [flat,flat,whole]
    have : runs = runs.take p ++ runs[p] :: runs.drop (p+1) := by rw [← List.drop_eq_getElem_cons h,List.take_append_drop]
    simp only [rows]
    conv => rhs; rw [this]
    simp only [List.map_append,List.map_cons,List.flatten_append,List.flatten_cons,List.append_assoc]
  have first_ : ∀ g < groups.val, (nats (cursors.val[p]'(by rw [held.rows]; omega)).val).getD g 0 =
      below gs g + (ids (items (runs.take p)) shift.val).count g := by
    intro g hg
    rw [← cell_get (by rw [held.rows]; omega),held.cells p (by omega) g,ite_eq_left hg,sums,
      above_count rows _ g p (by rw [lenR]; omega) (cells g),flat]
    simp only [rows,List.map_take]
  have width : (cursors.val[p]'(by rw [held.rows]; omega)).val.length = groups.val := by
    rw [held.widths p (by omega)]; exact (columns p h).1
  have mine := inside _ (List.getElem_mem h)
  have room : ∀ g, (nats (cursors.val[p]'(by rw [held.rows]; omega)).val).getD g 0 + (ids (runs[p]).val shift.val).count g ≤ Std.U32.max := by
    intro g
    by_cases hg : g < groups.val
    · rw [first_ g hg]
      have : below gs (g+1) = below gs g + gs.count g := below_succ gs g
      have := most (g+1)
      have : (ids (items (runs.take p)) shift.val).count g + (ids (runs[p]).val shift.val).count g ≤ gs.count g := by
        rw [← around,List.count_append,List.count_append]; omega
      omega
    · have zero : (nats (cursors.val[p]'(by rw [held.rows]; omega)).val).getD g 0 = 0 := by
        rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none_iff.mpr (by simp only [nats,List.length_map]; omega)]; rfl
      have : (ids (runs[p]).val shift.val).count g ≤ (runs[p]).val.length := by
        have := List.count_le_length (a := g) (l := ids (runs[p]).val shift.val); simpa [ids] using this
      have := part p h
      omega
  have lenAll : start.val + (runs[p]).val.length ≤ (items runs).length := by
    have := congrArg List.length around
    simp only [List.length_append,before] at this
    have : (ids (runs[p]).val shift.val).length = (runs[p]).val.length := by simp [ids]
    omega
  obtain ⟨last,scattered⟩ := scatter_exact inst step law runs[p] (cursors.val[p]'(by rw [held.rows]; omega)).slice shift start w small
    (fun g hg => by show g < (cursors.val[p]'(by rw [held.rows]; omega)).val.length; rw [width]; exact mine g hg) room
    (Nat.le_trans lenAll few)
  refine ⟨last,scattered.trans ?_⟩
  have slots := writes_slot (ids (runs[p]).val shift.val) (ids (items (runs.take p)) shift.val) (ids (items (runs.drop (p+1))) shift.val)
    (nats (cursors.val[p]'(by rw [held.rows]; omega)).val) (fun g hg => by simp only [nats,List.length_map]; rw [width]; exact mine g hg)
    (fun g hg => by rw [around]; exact first_ g (mine g hg))
  rw [before,around] at slots
  rw [show nats (cursors.val[p]'(by rw [held.rows]; omega)).slice.val = nats (cursors.val[p]'(by rw [held.rows]; omega)).val from rfl,slots]
  simp [ids]

theorem store_length (ws : List (Nat × Nat)) (out : List Nat) : (store out ws).length = out.length := by
  induction ws generalizing out with
  | nil => rfl
  | cons w ws ih => rw [store,List.foldl_cons,← store,ih,List.length_set]

/-- A write to a slot of its own can be read back. -/
theorem store_get (ws : List (Nat × Nat)) (out : List Nat) (once : (ws.map (·.1)).Nodup) (inside : ∀ w ∈ ws, w.1 < out.length)
    (w : Nat × Nat) (mem : w ∈ ws) : (store out ws).getD w.1 0 = w.2 := by
  have other : ∀ (ws : List (Nat × Nat)) (out : List Nat) (s : Nat), s ∉ ws.map (·.1) → (store out ws).getD s 0 = out.getD s 0 := by
    intro ws
    induction ws with
    | nil => intro _ _ _; rfl
    | cons v ws ih =>
      intro out s no
      simp only [List.map_cons,List.mem_cons,not_or] at no
      rw [store,List.foldl_cons,← store,ih _ s no.2]
      simp [List.getD_eq_getElem?_getD,List.getElem?_set,Ne.symm no.1]
  induction ws generalizing out with
  | nil => simp at mem
  | cons v ws ih =>
    simp only [List.map_cons,List.nodup_cons] at once
    rw [store,List.foldl_cons,← store]
    rcases List.mem_cons.mp mem with rfl | mem
    · rw [other _ _ _ once.1]
      simp [List.getD_eq_getElem?_getD,List.getElem?_set,inside w List.mem_cons_self]
    · exact ih _ once.2 (fun u hu => by rw [List.length_set]; exact inside u (List.mem_cons_of_mem _ hu)) mem

private theorem count_range (xs : List Nat) (p : Nat → Bool) : xs.countP p = (List.range xs.length).countP fun j => p (xs.getD j 0) := by
  have : xs = (List.range xs.length).map fun j => xs.getD j 0 := by
    apply List.ext_getElem (by simp)
    intro i h _
    simp [List.getD_eq_getElem?_getD,h]
  conv => lhs; rw [this]
  rw [List.countP_map]; rfl

/-- The items of one group, in order. -/
def members (gs : List Nat) (g n : Nat) : List Nat := (List.range n).filter fun k => gs.getD k 0 = g

private theorem members_succ (gs : List Nat) (g n : Nat) :
    members gs g (n+1) = members gs g n ++ if gs.getD n 0 = g then [n] else [] := by
  rw [members,List.range_succ,List.filter_append,members]
  by_cases h : gs.getD n 0 = g
  · rw [ite_eq_left h]; simp only [List.filter_cons,h,decide_true,ite_true,List.filter_nil]
  · rw [ite_eq_right h]; simp only [List.filter_cons,h,decide_false,Bool.false_eq_true,ite_false,List.filter_nil]

private theorem members_length (gs : List Nat) (g n : Nat) (h : n ≤ gs.length) : (members gs g n).length = (gs.take n).count g := by
  induction n with
  | zero => simp [members]
  | succ n ih =>
    rw [members_succ,List.length_append,ih (by omega),List.take_succ_eq_append_getElem (by omega),List.count_append]
    have : gs.getD n 0 = gs[n] := by simp [List.getD_eq_getElem?_getD,show n < gs.length by omega]
    rw [this]
    by_cases e : gs[n] = g <;> simp [e]

private theorem members_take (gs : List Nat) (g k : Nat) {n : Nat} (h : k ≤ n) : ∃ more, members gs g n = members gs g k ++ more := by
  induction n with
  | zero => exact ⟨[],by rw [Nat.le_zero.mp h]; simp⟩
  | succ n ih =>
    rcases Nat.lt_or_ge n k with lt | le
    · exact ⟨[],by rw [show k = n+1 by omega]; simp⟩
    · obtain ⟨more,e⟩ := ih le
      exact ⟨more ++ if gs.getD n 0 = g then [n] else [],by rw [members_succ,e,List.append_assoc]⟩

/-- An item stands in its group after the earlier items of that group. -/
private theorem member_at (gs : List Nat) (k : Nat) (h : k < gs.length) :
    (members gs (gs.getD k 0) gs.length)[(gs.take k).count (gs.getD k 0)]? = some k := by
  obtain ⟨more,e⟩ := members_take gs (gs.getD k 0) (k+1) (show k+1 ≤ gs.length by omega)
  rw [e,members_succ,ite_eq_left rfl,← members_length gs _ k (by omega),List.append_assoc,List.getElem?_append_right (Nat.le_refl _)]
  simp

private theorem members_group (gs : List Nat) (g : Nat) (m : Nat) (h : m < (members gs g gs.length).length) :
    ∃ k, k < gs.length ∧ gs.getD k 0 = g ∧ (gs.take k).count g = m ∧ (members gs g gs.length)[m] = k := by
  have mem := List.getElem_mem h
  generalize e : (members gs g gs.length)[m] = k at mem
  simp only [members,List.mem_filter,List.mem_range,decide_eq_true_eq] at mem
  refine ⟨k,mem.1,mem.2,?_,rfl⟩
  have at_ := member_at gs k mem.1
  rw [mem.2] at at_
  obtain ⟨h',e'⟩ := List.getElem?_eq_some_iff.mp at_
  have nodup : (members gs g gs.length).Nodup := List.nodup_range.filter _
  exact (List.Nodup.getElem_inj_iff nodup).mp (e'.trans e.symm)

/-- After the coarse pass a group's part of the array lists its items in order. -/
theorem grouped_part (gs grouped : List Nat) (len : grouped.length = gs.length)
    (coarse : ∀ k < gs.length, grouped.getD (slot gs k) 0 = k) (g : Nat) :
    (grouped.drop (below gs g)).take (gs.count g) = members gs g gs.length := by
  have size : (members gs g gs.length).length = gs.count g := by rw [members_length gs g _ (Nat.le_refl _),List.take_length]
  have fits : below gs g + gs.count g ≤ gs.length := by
    rw [← below_succ]; exact List.countP_le_length
  refine List.ext_getElem (by rw [size,List.length_take,List.length_drop]; omega) fun m h1 h2 => ?_
  obtain ⟨k,hk,own,rank,is⟩ := members_group gs g m h2
  have := coarse k hk
  rw [slot,own,rank,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega)] at this
  rw [is,List.getElem_take,List.getElem_drop]
  exact this

/-- Sorting a group by the low bits puts each of its items at the place of the stable sort by the whole bucket. -/
theorem refined (bs : List Nat) (shift k : Nat) (h : k < bs.length) :
    let gs := bs.map (· / 2^shift)
    let g := gs.getD k 0
    let part := members gs g gs.length
    let keys := part.map fun j => bs.getD j 0 - g * 2^shift
    let m := (gs.take k).count g
    slot bs k = below gs g + slot keys m := by
  intro gs g part keys m
  have lenG : gs.length = bs.length := by simp [gs]
  have group (j : Nat) (hj : j < bs.length) : gs.getD j 0 = bs.getD j 0 / 2^shift := by
    simp [gs,List.getD_eq_getElem?_getD,hj]
  have pos := Nat.two_pow_pos shift
  have own : g = bs.getD k 0 / 2^shift := group k h
  have at_ := member_at gs k (by omega)
  have hm : m < part.length := (List.getElem?_eq_some_iff.mp at_).1
  have key : keys.getD m 0 = bs.getD k 0 - g * 2^shift := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_map,at_]; rfl
  have least : g * 2^shift ≤ bs.getD k 0 := by rw [own]; exact Nat.div_mul_le_self _ _
  have split (j : Nat) (hj : j < bs.length) :
      (bs.getD j 0 < bs.getD k 0 ↔ gs.getD j 0 < g ∨ gs.getD j 0 = g ∧ bs.getD j 0 - g * 2^shift < bs.getD k 0 - g * 2^shift) ∧
      (bs.getD j 0 = bs.getD k 0 ↔ gs.getD j 0 = g ∧ bs.getD j 0 - g * 2^shift = bs.getD k 0 - g * 2^shift) := by
    have a : gs.getD j 0 * 2^shift ≤ bs.getD j 0 := by rw [group j hj]; exact Nat.div_mul_le_self _ _
    have b : bs.getD j 0 < (gs.getD j 0 + 1) * 2^shift := by rw [group j hj]; exact Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) pos
    have c : bs.getD k 0 < (g + 1) * 2^shift := by rw [own]; exact Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) pos
    rcases Nat.lt_trichotomy (gs.getD j 0) g with lt | eq | gt
    · have : (gs.getD j 0 + 1) * 2^shift ≤ g * 2^shift := Nat.mul_le_mul_right _ lt
      constructor <;> constructor <;> intro x <;> omega
    · rw [eq] at a b; constructor <;> constructor <;> intro x <;> omega
    · have : (g + 1) * 2^shift ≤ gs.getD j 0 * 2^shift := Nat.mul_le_mul_right _ gt
      constructor <;> constructor <;> intro x <;> omega
  have lower : below bs (bs.getD k 0) = below gs g + below keys (keys.getD m 0) := by
    have one : below bs (bs.getD k 0) = (List.range bs.length).countP fun j => bs.getD j 0 < bs.getD k 0 := count_range _ _
    have two : below gs g = (List.range bs.length).countP fun j => gs.getD j 0 < g := by rw [← lenG]; exact count_range _ _
    have three : below keys (keys.getD m 0) = (List.range bs.length).countP fun j =>
        gs.getD j 0 = g ∧ bs.getD j 0 - g * 2^shift < bs.getD k 0 - g * 2^shift := by
      rw [below,key]; simp only [keys,part,members,List.countP_map,List.countP_filter,lenG]
      exact List.countP_congr fun j _ => by simp [and_comm]
    rw [one,two,three]
    have disjoint : ∀ (l : List Nat), (∀ j ∈ l, j < bs.length) → (l.countP fun j => bs.getD j 0 < bs.getD k 0) =
        (l.countP fun j => gs.getD j 0 < g) +
        l.countP fun j => gs.getD j 0 = g ∧ bs.getD j 0 - g * 2^shift < bs.getD k 0 - g * 2^shift := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons j l ih =>
        intro all
        have here := (split j (all j List.mem_cons_self)).1
        rw [List.countP_cons,List.countP_cons,List.countP_cons,ih fun i hi => all i (List.mem_cons_of_mem _ hi)]
        simp only [decide_eq_true_eq]
        by_cases a : gs.getD j 0 < g
        · have : ¬ (gs.getD j 0 = g ∧ bs.getD j 0 - g * 2^shift < bs.getD k 0 - g * 2^shift) := fun x => by omega
          rw [ite_eq_left (here.mpr (.inl a)),ite_eq_left a,ite_eq_right this]; omega
        · by_cases b : gs.getD j 0 = g ∧ bs.getD j 0 - g * 2^shift < bs.getD k 0 - g * 2^shift
          · rw [ite_eq_left (here.mpr (.inr b)),ite_eq_right a,ite_eq_left b]; omega
          · rw [ite_eq_right (fun x => (here.mp x).elim a b),ite_eq_right a,ite_eq_right b]; omega
    exact disjoint _ fun j hj => List.mem_range.mp hj
  have earlier_ : (bs.take k).count (bs.getD k 0) = (keys.take m).count (keys.getD m 0) := by
    obtain ⟨more,e⟩ := members_take gs g k (show k ≤ gs.length by omega)
    have cut : part.take m = members gs g k := by
      show (members gs g gs.length).take m = _
      rw [e]; exact List.take_left' (members_length gs g k (by omega))
    rw [← List.map_take,cut,key]
    have take_ : (bs.take k).count (bs.getD k 0) = (List.range k).countP fun j => bs.getD j 0 = bs.getD k 0 := by
      rw [List.count,count_range,List.length_take,Nat.min_eq_left (Nat.le_of_lt h)]
      refine List.countP_congr fun j hj => ?_
      have hj := List.mem_range.mp hj
      have : (bs.take k).getD j 0 = bs.getD j 0 := by simp [List.getD_eq_getElem?_getD,List.getElem?_take,hj]
      rw [this]; simp
    rw [take_,members,List.count,List.countP_map,List.countP_filter]
    refine List.countP_congr fun j hj => ?_
    have := (split j (by have := List.mem_range.mp hj; omega)).2
    simp only [decide_eq_true_eq,Function.comp,beq_iff_eq,Bool.and_eq_true]
    rw [this]; exact and_comm
  rw [slot,slot,lower,earlier_,Nat.add_assoc]

/-- The whole order, for any number of symbols, runs and buckets. Once the runs have written their positions, sorting a group
by the low bits puts each position at the place of the stable sort by bucket: after all symbols of lower buckets and the
earlier ones of its own. -/
theorem stable (buckets : Slice Std.U32) (shift : Std.U32) (small : shift.val < 32) (grouped : List Std.U32)
    (few : buckets.val.length ≤ Std.U32.max) (len : grouped.length = buckets.val.length)
    (coarse : ∀ k < buckets.val.length, (nats grouped).getD (slot (ids buckets.val shift.val) k) 0 = k)
    (group : Std.Usize) (high : group.val * 2^shift.val ≤ Std.U32.max) (positions : Slice Std.U32)
    (part : positions.val = (grouped.drop (below (ids buckets.val shift.val) group.val)).take ((ids buckets.val shift.val).count group.val)) :
    ∃ out, fine_order positions buckets group shift = ok out ∧ out.val.length = positions.val.length ∧
      ∀ k < buckets.val.length, (ids buckets.val shift.val).getD k 0 = group.val →
        below (ids buckets.val shift.val) group.val ≤ slot (nats buckets.val) k ∧
        slot (nats buckets.val) k - below (ids buckets.val shift.val) group.val < positions.val.length ∧
        (nats out.val).getD (slot (nats buckets.val) k - below (ids buckets.val shift.val) group.val) 0 = k := by
  let gs := ids buckets.val shift.val
  have both : gs = (nats buckets.val).map (· / 2^shift.val) := by simp [gs,ids,nats]
  have lenG : gs.length = buckets.val.length := by simp [gs,ids]
  have lenB : (nats buckets.val).length = buckets.val.length := by simp [nats]
  have listed : nats positions.val = members gs group.val gs.length := by
    rw [part,← grouped_part gs (nats grouped) (by simp [nats,len,lenG]) (fun k hk => coarse k (by omega)) group.val]
    simp only [nats,List.map_take,List.map_drop]; rfl
  have mem (p : Std.U32) (h : p ∈ positions.val) : p.val < buckets.val.length ∧ gs.getD p.val 0 = group.val := by
    have : p.val ∈ members gs group.val gs.length := by rw [← listed]; exact List.mem_map_of_mem h
    simp only [members,List.mem_filter,List.mem_range,decide_eq_true_eq] at this
    exact ⟨by omega,this.2⟩
  have div (k : Nat) (h : k < buckets.val.length) : gs.getD k 0 = (nats buckets.val).getD k 0 / 2^shift.val := by
    rw [both]; simp [List.getD_eq_getElem?_getD,show k < (nats buckets.val).length by omega]
  have own : InGroup buckets.val (group.val * 2^shift.val) (2^shift.val) positions.val :=
    ⟨fun p h => (mem p h).1,fun p h => by
      obtain ⟨a,b⟩ := mem p h
      rw [div _ a] at b
      have low_ := Nat.div_mul_le_self ((nats buckets.val).getD p.val 0) (2^shift.val)
      have high_ : (nats buckets.val).getD p.val 0 < ((nats buckets.val).getD p.val 0 / 2^shift.val + 1) * 2^shift.val :=
        Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (Nat.two_pow_pos _)
      rw [b] at low_ high_
      rw [Nat.add_mul,Nat.one_mul] at high_
      exact ⟨low_,by omega⟩⟩
  have lenP : positions.val.length ≤ buckets.val.length := by
    rw [part,List.length_take,List.length_drop]; omega
  obtain ⟨out,run,is⟩ := fine_exact positions buckets group shift small high (Nat.le_trans lenP few) own
  refine ⟨out,run,?_,fun k hk mine => ?_⟩
  · have := congrArg List.length is
    rw [store_length] at this
    simpa [nats] using this
  have mine : gs.getD k 0 = group.val := mine
  let keys := low buckets.val (group.val * 2^shift.val) positions.val
  have sameKeys : keys = (members gs group.val gs.length).map fun j => (nats buckets.val).getD j 0 - group.val * 2^shift.val := by
    rw [← listed]; simp [keys,low,nats]
  have place := refined (nats buckets.val) shift.val k (by omega)
  dsimp only at place
  rw [← both,mine,← sameKeys] at place
  have at_ := member_at gs k (by omega)
  rw [mine] at at_
  obtain ⟨hm,_⟩ := List.getElem?_eq_some_iff.mp at_
  generalize e : (gs.take k).count group.val = m at place at_ hm
  have lenK : keys.length = (nats positions.val).length := by simp [keys,low,nats]
  have value : (nats positions.val).getD m 0 = k := by rw [listed,List.getD_eq_getElem?_getD,at_]; rfl
  have inside : slot keys m < keys.length :=
    List.mem_range.mp ((slots_perm keys).mem_iff.mp (List.mem_map_of_mem (List.mem_range.mpr (by rw [lenK,listed]; exact hm))))
  refine ⟨by rw [place]; exact Nat.le_add_right _ _,by rw [place,Nat.add_sub_cancel_left]; simpa [keys,low] using inside,?_⟩
  rw [place,Nat.add_sub_cancel_left,is]
  have got := store_get ((List.range keys.length).map fun m => (slot keys m,(nats positions.val).getD m 0)) (nats positions.val)
    (by rw [List.map_map]; exact (slots_perm keys).nodup_iff.mpr List.nodup_range)
    (fun w hw => by
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
      have := (slots_perm keys).mem_iff.mp (List.mem_map_of_mem hi)
      rw [← lenK]; exact List.mem_range.mp this)
    (slot keys m,(nats positions.val).getD m 0) (List.mem_map_of_mem (List.mem_range.mpr (by rw [lenK,listed]; exact hm)))
  rw [value] at got
  exact got

#print axioms slots_perm
#print axioms slot_order
#print axioms counts_exact
#print axioms prefixes_exact
#print axioms writes_slot
#print axioms scatter_exact
#print axioms fine_exact
#print axioms coarse_exact
#print axioms stable
end ExportOrder
