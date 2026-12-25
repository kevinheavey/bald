import BucketSort
import Straight

/-! The scatter of `bald-bucket-sort`. Each worker counts the items of its chunk in every bucket, the prefix sums give every
worker a cursor for every bucket, and the worker then writes each item at its bucket's cursor. The writes are unsafe, so no
two may share a slot and none may be left out. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_bucket_sort
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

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

/-- `advance` for each item of a chunk in turn: what the closures of `Plan::count` and `PositionedRow::destinations` do. -/
def walk (cursors : Slice Std.Usize) : List Std.Usize → Result (List Std.Usize × Slice Std.Usize)
  | [] => ok ([],cursors)
  | id :: ids => do
    let (at_,cursors) ← advance cursors id
    let (rest,cursors) ← walk cursors ids
    ok (at_ :: rest,cursors)

/-- The cursors as numbers. -/
def nats (xs : List Std.Usize) : List Nat := xs.map (·.val)

private theorem nats_get (xs : List Std.Usize) (b : Nat) (h : b < xs.length) : (nats xs).getD b 0 = (xs[b]).val := by
  simp [nats,List.getD_eq_getElem?_getD,h]

theorem advance_exact (cursors : Slice Std.Usize) (id : Std.Usize) (h : id.val < cursors.val.length)
    (room : (nats cursors.val).getD id.val 0 < Std.Usize.max) :
    ∃ at_ next, advance cursors id = ok (at_,next) ∧ at_.val = (nats cursors.val).getD id.val 0 ∧
      nats next.val = (nats cursors.val).set id.val (at_.val + 1) := by
  rw [nats_get _ _ h] at *
  obtain ⟨⟨x,back⟩,run,rfl,rfl⟩ := Straight.result (Slice.index_mut_usize_spec cursors id h)
  obtain ⟨y,a,a',v⟩ := Straight.plusSize (cursors.val[id.val]) 1#usize (by simp; omega)
  refine ⟨_,cursors.set id y,?_,rfl,?_⟩
  · simp only [advance,run,bind_ok,bind_tc_ok,uncurry,a,a',lift]
  · simp only [nats,Slice.set_val_eq,List.map_set,v]
    rfl

/-- Where the items of a chunk go, from the cursors at its start. -/
def places (cursors : List Nat) (ids : List Nat) : List Nat :=
  (List.range ids.length).map fun i => cursors.getD (ids.getD i 0) 0 + (ids.take i).count (ids.getD i 0)

private theorem places_cons (cursors ids : List Nat) (id : Nat) (h : id < cursors.length) :
    places cursors (id :: ids) =
      cursors.getD id 0 :: places (cursors.set id (cursors.getD id 0 + 1)) ids := by
  rw [places,List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map,places]
  refine congrArg₂ _ (by simp) (List.map_congr_left ?_)
  intro i _
  simp only [Function.comp,List.getD_cons_succ,List.take_succ_cons,List.count_cons,beq_iff_eq,
    List.getD_eq_getElem?_getD,List.getElem?_set,h,List.getElem?_cons_succ,Nat.succ_eq_add_one]
  by_cases same : id = ids[i]?.getD 0
  · simp [← same]; omega
  · simp [same]

theorem walk_exact (ids : List Std.Usize) (cursors : Slice Std.Usize) (inside : ∀ id ∈ ids, id.val < cursors.val.length)
    (room : ∀ b, (nats cursors.val).getD b 0 + (nats ids).count b ≤ Std.Usize.max) :
    ∃ out last, walk cursors ids = ok (out,last) ∧ nats out = places (nats cursors.val) (nats ids) ∧
      last.val.length = cursors.val.length ∧
      ∀ b < cursors.val.length, (nats last.val).getD b 0 = (nats cursors.val).getD b 0 + (nats ids).count b := by
  induction ids generalizing cursors with
  | nil => exact ⟨[],cursors,rfl,rfl,rfl,fun _ _ => by simp [nats]⟩
  | cons id ids ih =>
    have here := inside id (by simp)
    have cons : nats (id :: ids) = id.val :: nats ids := rfl
    have one := room id.val
    rw [cons,List.count_cons_self] at one
    obtain ⟨x,next,run,xv,nv⟩ := advance_exact cursors id here (by omega)
    have len : next.val.length = cursors.val.length := by simpa [nats] using congrArg List.length nv
    have cell : ∀ b, (nats next.val).getD b 0 =
        if id.val = b then (nats cursors.val).getD b 0 + 1 else (nats cursors.val).getD b 0 := by
      intro b
      have : id.val < (nats cursors.val).length := by simpa [nats] using here
      rw [nv,xv]
      simp only [List.getD_eq_getElem?_getD,List.getElem?_set,this]
      split_ifs with e
      · subst e; simp
      · rfl
    obtain ⟨out,last,more,ov,ll,cv⟩ := ih next (fun j hj => by rw [len]; exact inside j (by simp [hj])) (by
      intro b
      have := room b
      rw [cons,List.count_cons] at this
      rw [cell]
      simp only [beq_iff_eq] at this
      split_ifs at * <;> omega)
    refine ⟨x :: out,last,by simp only [walk,run,more,bind_ok,bind_tc_ok,uncurry],?_,by omega,?_⟩
    · rw [cons,places_cons _ _ _ (by simpa [nats] using here),← xv,← nv,← ov]; rfl
    · intro b hb
      rw [cv b (by omega),cell,cons,List.count_cons]
      simp only [beq_iff_eq]
      split_ifs <;> omega

/-- The number in column `b` of row `p`. -/
def cell {B : Type} (rows : List (Plan B)) (p b : Nat) : Nat := ((rows.map fun r => nats r.cursors.val).getD p []).getD b 0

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

private theorem cell_get {B : Type} {rows : List (Plan B)} {p : Nat} (h : p < rows.length) (b : Nat) :
    cell rows p b = (nats (rows[p]).cursors.val).getD b 0 := by
  simp [cell,List.getD_eq_getElem?_getD,h]

/-- `new` is `old` with each cursor of column `b` replaced by the sum of `at_` and the counts above it. -/
structure Column {B : Type} (b at_ : Nat) (old new : List (Plan B)) : Prop where
  rows : new.length = old.length
  widths : ∀ p (h : p < old.length), (new[p]'(by omega)).cursors.val.length = (old[p]).cursors.val.length
  ids : ∀ p (h : p < old.length), (new[p]'(by omega)).ids = (old[p]).ids
  cells : ∀ p < old.length, ∀ c, cell new p c = if c = b then at_ + above (cell old) b p else cell old p c

private theorem put (v : alloc.vec.Vec Std.Usize) (b x : Std.Usize) : (v.set b x).val = v.val.set b.val x := by simp

private theorem inner {B : Type} (s : Slice (Plan B)) (b start : Std.Usize)
    (wide : ∀ p (h : p < s.val.length), b.val < (s.val[p]).cursors.val.length)
    (room : start.val + above (cell s.val) b.val s.val.length ≤ Std.Usize.max) (left : Nat) :
    ∀ (i : Nat) (at_ : Std.Usize) (back : core.slice.iter.IterMut (Plan B) → core.slice.iter.IterMut (Plan B)) (saved : List (Plan B)),
      i + left = s.val.length → at_.val = start.val + above (cell s.val) b.val i → saved.length = i →
      (∀ t : core.slice.iter.IterMut (Plan B), t.slice.val.length = s.val.length → (back t).slice.val = saved ++ t.slice.val.drop i) →
      (∀ p (_ : p < i) (_ : p < s.val.length) (_ : p < saved.length), ∃ x : Std.Usize, x.val = start.val + above (cell s.val) b.val p ∧
        saved[p] = { s.val[p] with cursors := (s.val[p]).cursors.set b x }) →
      ∃ last it fin, prefixes_loop0_loop0 ⟨s,i⟩ back at_ b = ok (last,it,fin) ∧
        last.val = start.val + above (cell s.val) b.val s.val.length ∧ Column b.val start.val s.val (fin it).slice.val := by
  induction left with
  | zero =>
    intro i at_ back saved len now size held done
    have over : ¬ i < s.len.val := by simp; omega
    refine ⟨at_,⟨s,i⟩,fun im => back im,?_,by rw [now]; congr 2,?_⟩
    · rw [prefixes_loop0_loop0,loop.eq_1]
      simp only [prefixes_loop0_loop0.body,core.slice.iter.IteratorIterMut.next,over,_root_.dite_false,uncurry,bind_ok,bind_tc_ok]
    · have all : (back ⟨s,i⟩).slice.val = saved := by
        rw [held ⟨s,i⟩ rfl]; simp only [List.drop_eq_nil_of_le (show s.val.length ≤ i by omega),List.append_nil]
      simp only [all]
      have row : ∀ p (h : p < s.val.length), ∃ x : Std.Usize, x.val = start.val + above (cell s.val) b.val p ∧
          saved[p]'(by omega) = { s.val[p] with cursors := (s.val[p]).cursors.set b x } := fun p h => done p (by omega) h (by omega)
      refine ⟨by omega,?_,?_,?_⟩
      · intro p h
        obtain ⟨x,_,e⟩ := row p h
        rw [e]
        exact (congrArg List.length (put _ _ _)).trans List.length_set
      · intro p h
        obtain ⟨x,_,e⟩ := row p h
        rw [e]
      · intro p h c
        obtain ⟨x,xv,e⟩ := row p h
        have w := wide p h
        rw [cell_get (by omega),cell_get h,e,← xv]
        change (nats ((s.val[p]).cursors.set b x).val).getD c 0 = _
        rw [put]
        simp only [nats,List.map_set,List.getD_eq_getElem?_getD,List.getElem?_set,List.length_map,w]
        by_cases same : c = b.val
        · simp [same]
        · simp [same,Ne.symm same]
  | succ left ih =>
    intro i at_ back saved len now size held done
    have here : i < s.val.length := by omega
    have here' : i < s.len.val := by simp; omega
    have w := wide i here
    have cellv : cell s.val i b.val = ((s.val[i]).cursors.val[b.val]).val := by
      rw [cell_get here]; exact nats_get _ _ w
    have grow : above (cell s.val) b.val (i+1) ≤ above (cell s.val) b.val s.val.length := above_mono _ _ here
    rw [above,cellv] at grow
    obtain ⟨sum,a,a',sv⟩ := Straight.plusSize at_ ((s.val[i]).cursors.val[b.val]) (by omega)
    obtain ⟨y,ry,yv⟩ := Straight.result (alloc.vec.Vec.index_usize_spec (s.val[i]).cursors b w)
    obtain ⟨⟨z,zb⟩,rz,zv,zbv⟩ := Straight.result (alloc.vec.Vec.index_mut_usize_spec (s.val[i]).cursors b w)
    subst yv
    let new : Plan B := { s.val[i] with cursors := (s.val[i]).cursors.set b at_ }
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
          refine ⟨at_,now,?_⟩
          rw [List.getElem_append_right (by omega)]
          simp [size,new]
          exact ⟨rfl,rfl⟩)
    refine ⟨last,it,fin,?_,lv,col⟩
    rw [← run,prefixes_loop0_loop0,prefixes_loop0_loop0,loop.eq_1]
    have look : (⟨s,i⟩ : core.slice.iter.IterMut (Plan B)).slice[i] = s.val[i] := rfl
    simp only [prefixes_loop0_loop0.body,core.slice.iter.IteratorIterMut.next,here',_root_.dite_true,uncurry,bind_ok,bind_tc_ok,
      look,alloc.vec.Vec.index_slice_index,alloc.vec.Vec.index_mut_slice_index,ry,rz,a,a',lift,zbv]
    rfl

private theorem stop (lo hi : Std.Usize) (h : ¬ lo.val < hi.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (none,⟨lo,hi⟩) := by
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,h]

private theorem onward (lo hi : Std.Usize) (h : lo.val < hi.val) :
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

/-- The sum of the first `b` columns over `rows` rows. -/
def base (f : Nat → Nat → Nat) (rows : Nat) : Nat → Nat
  | 0 => 0
  | b+1 => base f rows b + above f b rows

private theorem base_mono (f : Nat → Nat → Nat) (rows : Nat) {a b : Nat} (h : a ≤ b) : base f rows a ≤ base f rows b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

/-- The first `k` columns of `new` hold prefix sums, by column and then by row. The rest are as in `old`. -/
structure Filled {B : Type} (k : Nat) (old new : List (Plan B)) : Prop where
  rows : new.length = old.length
  widths : ∀ p (h : p < old.length), (new[p]'(by omega)).cursors.val.length = (old[p]).cursors.val.length
  ids : ∀ p (h : p < old.length), (new[p]'(by omega)).ids = (old[p]).ids
  cells : ∀ p < old.length, ∀ c, cell new p c =
    if c < k then base (cell old) old.length c + above (cell old) c p else cell old p c

private theorem Filled.next {B : Type} {k : Nat} {old mid new : List (Plan B)} (h : Filled k old mid)
    (col : Column k (base (cell old) old.length k) mid new) : Filled (k+1) old new := by
  have same : ∀ p < old.length, cell mid p k = cell old p k := fun p hp => by
    rw [h.cells p hp k]; simp
  refine ⟨by rw [col.rows,h.rows],fun p hp => ?_,fun p hp => ?_,fun p hp c => ?_⟩
  · rw [col.widths p (by rw [h.rows]; exact hp),h.widths p hp]
  · rw [col.ids p (by rw [h.rows]; exact hp),h.ids p hp]
  · rw [col.cells p (by rw [h.rows]; exact hp) c]
    by_cases eq : c = k
    · subst eq
      rw [ite_eq_left rfl,ite_eq_left (Nat.lt_succ_self _),above_congr (fun q hq => same q (by omega))]
    · rw [ite_eq_right eq,h.cells p hp c]
      by_cases lt : c < k
      · rw [ite_eq_left lt,ite_eq_left (by omega)]
      · rw [ite_eq_right lt,ite_eq_right (by omega)]

private theorem outer {B : Type} (old : List (Plan B)) (buckets : Std.Usize)
    (wide : ∀ p (h : p < old.length), buckets.val ≤ (old[p]).cursors.val.length)
    (room : base (cell old) old.length buckets.val ≤ Std.Usize.max) (left : Nat) :
    ∀ (k at_ : Std.Usize) (plans : Slice (Plan B)) (starts : alloc.vec.Vec Std.Usize),
      k.val + left = buckets.val → at_.val = base (cell old) old.length k.val → Filled k.val old plans.val →
      nats starts.val = (List.range k.val).map (base (cell old) old.length) →
      ∃ plans' starts' last, prefixes_loop0 ⟨k,buckets⟩ plans starts at_ = ok (plans',starts',last) ∧
        last.val = base (cell old) old.length buckets.val ∧ Filled buckets.val old plans'.val ∧
        nats starts'.val = (List.range buckets.val).map (base (cell old) old.length) := by
  induction left with
  | zero =>
    intro k at_ plans starts len now held list
    obtain rfl : k = buckets := UScalar.eq_of_val_eq (by omega)
    refine ⟨plans,starts,at_,?_,now,held,list⟩
    rw [prefixes_loop0,loop.eq_1]
    simp only [prefixes_loop0.body,stop k k (Nat.lt_irrefl _),uncurry,bind_ok,bind_tc_ok]
  | succ left ih =>
    intro k at_ plans starts len now held list
    obtain ⟨j,jv,step⟩ := onward k buckets (by omega)
    have count : starts.val.length = k.val := by simpa [nats] using congrArg List.length list
    have small := UScalar.hmax buckets
    obtain ⟨starts1,push,pv⟩ := Straight.result (alloc.vec.Vec.push_spec starts at_ (by scalar_tac))
    have same : ∀ q < old.length, cell plans.val q k.val = cell old q k.val := fun q hq => by
      rw [held.cells q hq k.val]; simp
    have total : above (cell plans.val) k.val plans.val.length = above (cell old) k.val old.length := by
      rw [held.rows]; exact above_congr same
    have next : base (cell old) old.length (k.val+1) ≤ base (cell old) old.length buckets.val := base_mono _ _ (by omega)
    have unfold_ : base (cell old) old.length (k.val+1) = base (cell old) old.length k.val + above (cell old) k.val old.length := rfl
    obtain ⟨last,it,fin,run,lv,col⟩ := inner plans k at_ (by
        intro p h
        have h' : p < old.length := by rw [← held.rows]; exact h
        rw [held.widths p h']
        have := wide p h'
        omega) (by rw [total,now]; omega) plans.val.length 0 at_ (fun im => im) [] (by omega) rfl rfl
      (fun t _ => by simp) (fun p h => absurd h (by omega))
    rw [now] at col
    obtain ⟨plans',starts',final,more,fv,ff,fl⟩ := ih j last (fin it).slice starts1 (by omega)
      (by rw [lv,total,now,jv,unfold_]) (by rw [jv]; exact held.next col) (by
        rw [pv,jv,List.range_succ,List.map_append,← list]
        simp [nats,now])
    refine ⟨plans',starts',final,?_,fv,ff,fl⟩
    rw [← more,prefixes_loop0,prefixes_loop0,loop.eq_1]
    simp only [prefixes_loop0.body,step,push,core.slice.Slice.iter_mut,run,uncurry,bind_ok,bind_tc_ok]

theorem prefixes_exact {B : Type} (plans : Slice (Plan B)) (buckets : Std.Usize) (small : buckets.val < Std.Usize.max)
    (wide : ∀ p (h : p < plans.val.length), buckets.val ≤ (plans.val[p]).cursors.val.length)
    (room : base (cell plans.val) plans.val.length buckets.val ≤ Std.Usize.max) :
    ∃ starts placed back, prefixes plans buckets = ok ((starts,placed),back) ∧ Filled buckets.val plans.val placed.val ∧
      nats starts.val = (List.range (buckets.val+1)).map (base (cell plans.val) plans.val.length) := by
  obtain ⟨n,a,a',_⟩ := Straight.plusSize buckets 1#usize (by simp; omega)
  obtain ⟨placed,starts,last,run,lv,held,list⟩ := outer plans.val buckets wide room buckets.val 0#usize 0#usize plans
    (alloc.vec.Vec.with_capacity Std.Usize n) (by simp) rfl
    ⟨rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ => by simp⟩ rfl
  have count : starts.val.length = buckets.val := by simpa [nats] using congrArg List.length list
  obtain ⟨starts1,push,pv⟩ := Straight.result (alloc.vec.Vec.push_spec starts last (by scalar_tac))
  refine ⟨starts1,placed,fun p => p,?_,held,?_⟩
  · simp only [prefixes,a,a',run,push,uncurry,bind_ok,bind_tc_ok,lift]
  · rw [pv,List.range_succ,List.map_append,← list]
    simp [nats,lv]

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

theorem places_slot (front row back : List Nat) (cursors : List Nat)
    (h : ∀ id ∈ row, cursors.getD id 0 = below (front ++ row ++ back) id + front.count id) :
    places cursors row = (List.range row.length).map fun i => slot (front ++ row ++ back) (front.length + i) := by
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  have here : (front ++ row ++ back).getD (front.length + i) 0 = row[i] := by
    simp [List.getD_eq_getElem?_getD,List.getElem?_append,hi]
  have there : row.getD i 0 = row[i] := by simp [List.getD_eq_getElem?_getD,hi]
  have cut : (front ++ row ++ back).take (front.length + i) = front ++ row.take i := by
    rw [List.append_assoc,List.take_length_add_append,List.take_append_of_le_length (Nat.le_of_lt hi)]
  rw [slot,here,there,cut,List.count_append,h _ (List.getElem_mem hi),Nat.add_assoc]

/-- Row by row, the plans hold how many items of each bucket the chunks have: what `advance` leaves of cursors that start at zero. -/
def Counted {B : Type} (buckets : Nat) (row : List Std.Usize) (plan : Plan B) : Prop :=
  ∃ zero slots last, nats zero.val = List.replicate buckets 0 ∧ walk zero row = ok (slots,last) ∧ last.val = plan.cursors.val

/-- Count each chunk, run `prefixes`, and take the slots of each chunk again from its new cursors. Together the chunks get
the slots of a stable sort by bucket, and `starts` has the first slot of each bucket, with the end last. By `slots_perm`
the slots are all of `0..n` with no repeats. -/
theorem scatter_exact {B : Type} (rows : List (List Std.Usize)) (plans : Slice (Plan B)) (buckets : Std.Usize)
    (small : buckets.val < Std.Usize.max) (fits : rows.flatten.length ≤ Std.Usize.max) (len : plans.val.length = rows.length)
    (inside : ∀ row ∈ rows, ∀ id ∈ row, id.val < buckets.val)
    (counted : ∀ p (h : p < rows.length), Counted buckets.val rows[p] (plans.val[p]'(by omega))) :
    ∃ starts placed back, prefixes plans buckets = ok ((starts,placed),back) ∧
      nats starts.val = (List.range (buckets.val+1)).map (below (nats rows.flatten)) ∧
      ∃ (same : placed.val.length = rows.length) (out : List (List Std.Usize)) (all : out.length = rows.length),
        (∀ p (h : p < rows.length), (placed.val[p]'(by omega)).ids = (plans.val[p]'(by omega)).ids) ∧
        (∀ p (h : p < rows.length), ∃ cursors last, cursors.val = (placed.val[p]'(by omega)).cursors.val ∧
          walk cursors rows[p] = ok (out[p]'(by omega),last)) ∧
        nats out.flatten = (List.range rows.flatten.length).map (slot (nats rows.flatten)) := by
  have flat : nats rows.flatten = (rows.map nats).flatten := by simp only [nats,List.map_flatten]; rfl
  have width : ∀ p (h : p < rows.length), (plans.val[p]'(by omega)).cursors.val.length = buckets.val ∧
      ∀ b < buckets.val, cell plans.val p b = (nats rows[p]).count b := by
    intro p h
    obtain ⟨zero,slots,last,zv,run,lv⟩ := counted p h
    have zl : zero.val.length = buckets.val := by simpa [nats] using congrArg List.length zv
    have none : ∀ b, (nats zero.val).getD b 0 = 0 := by
      intro b; rw [zv]; simp only [List.getD_eq_getElem?_getD,List.getElem?_replicate]; split_ifs <;> rfl
    have few : ∀ b, (nats rows[p]).count b ≤ Std.Usize.max := by
      intro b
      have a := (List.count_le_length (a := b) (l := nats rows[p]))
      have c := (List.sublist_flatten_of_mem (List.getElem_mem h)).length_le
      simp only [nats,List.length_map] at *
      omega
    obtain ⟨_,last',run',_,ll,cv⟩ := walk_exact rows[p] zero (fun id hid => by
      rw [zl]; exact inside _ (List.getElem_mem h) id hid) (fun b => by rw [none]; simpa using few b)
    rw [run] at run'
    simp only [Result.ok.injEq,Prod.mk.injEq] at run'
    obtain ⟨_,rfl⟩ := run'
    refine ⟨by rw [← lv,ll,zl],fun b hb => ?_⟩
    have := cv b (by omega)
    rw [none,Nat.zero_add,lv] at this
    rw [cell_get (by omega)]
    exact this
  have cells : ∀ b < buckets.val, ∀ q (hq : q < (rows.map nats).length), cell plans.val q b = ((rows.map nats)[q]).count b := by
    intro b hb q hq
    rw [List.getElem_map]
    exact (width q (by simpa using hq)).2 b hb
  have sums : ∀ b ≤ buckets.val, base (cell plans.val) plans.val.length b = below (nats rows.flatten) b := by
    intro b hb
    rw [flat,← base_below (rows.map nats) (cell plans.val) b (fun c hc => cells c (by omega)),List.length_map,len]
  have most : ∀ b, below (nats rows.flatten) b ≤ rows.flatten.length := fun b =>
    Nat.le_trans List.countP_le_length (by rw [nats,List.length_map])
  obtain ⟨starts,placed,back,run,held,sv⟩ := prefixes_exact plans buckets small
    (fun p h => by rw [(width p (by omega)).1]) (by rw [sums _ (Nat.le_refl _)]; have := most buckets.val; omega)
  have same : placed.val.length = rows.length := by rw [held.rows,len]
  refine ⟨starts,placed,back,run,?_,same,?_⟩
  · rw [sv]
    exact List.map_congr_left fun b hb => sums b (by rw [List.mem_range] at hb; omega)
  have upto : ∀ (n : Nat) (_ : n ≤ rows.length), ∃ (out : List (List Std.Usize)) (all : out.length = n),
      (∀ p (h : p < n), ∃ cursors last, cursors.val = (placed.val[p]'(by omega)).cursors.val ∧
        walk cursors (rows[p]'(by omega)) = ok (out[p]'(by omega),last)) ∧
      nats out.flatten = (List.range (rows.take n).flatten.length).map (slot (nats rows.flatten)) := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨[],rfl,fun p h => absurd h (by omega),rfl⟩
    | succ n ih =>
      intro le
      obtain ⟨out,all,good,ov⟩ := ih (by omega)
      have hn : n < rows.length := by omega
      let cursors : Slice Std.Usize := (placed.val[n]'(by omega)).cursors.slice
      have cl : cursors.val.length = buckets.val := by
        have := held.widths n (by omega)
        rw [(width n hn).1] at this
        exact this
      have start : ∀ b < buckets.val, (nats cursors.val).getD b 0 =
          below (nats rows.flatten) b + (nats (rows.take n).flatten).count b := by
        intro b hb
        have := held.cells n (by omega) b
        rw [ite_eq_left hb,sums b (by omega),cell_get (by omega),
          above_count (rows.map nats) _ b n (by simp; omega) (cells b hb)] at this
        rw [← List.map_take] at this
        have e : nats (rows.take n).flatten = ((rows.take n).map nats).flatten := by simp only [nats,List.map_flatten]; rfl
        rw [e]
        exact this
      have split : nats rows.flatten =
          nats (rows.take n).flatten ++ nats rows[n] ++ nats (rows.drop (n+1)).flatten := by
        have e : rows = rows.take n ++ rows[n] :: rows.drop (n+1) := by
          rw [← List.drop_eq_getElem_cons hn,List.take_append_drop]
        refine (congrArg (fun r => nats (List.flatten r)) e).trans ?_
        simp only [List.flatten_append,List.flatten_cons,nats,List.map_append,List.append_assoc]
      have total : ∀ b < buckets.val, below (nats rows.flatten) b + (nats rows.flatten).count b ≤ rows.flatten.length := by
        intro b _
        rw [← below_succ]; exact most _
      obtain ⟨here,last,walked,hv,_,_⟩ := walk_exact rows[n] cursors
        (fun id hid => by rw [cl]; exact inside _ (List.getElem_mem hn) id hid) (by
          intro b
          by_cases hb : b < buckets.val
          · have t := total b hb
            rw [split] at t
            rw [start b hb,split]
            simp only [List.count_append] at *
            omega
          · have z : (nats cursors.val).getD b 0 = 0 := by
              simp [nats,List.getD_eq_getElem?_getD,List.getElem?_eq_none (show cursors.val.length ≤ b by omega)]
            have c : (nats rows[n]).count b = 0 := by
              rw [List.count_eq_zero]
              intro mem
              obtain ⟨id,hid,rfl⟩ := List.mem_map.mp mem
              exact hb (inside _ (List.getElem_mem hn) id hid)
            omega)
      refine ⟨out ++ [here],by simp [all],?_,?_⟩
      · intro p h
        by_cases old : p < n
        · obtain ⟨c,l,a,b⟩ := good p old
          exact ⟨c,l,a,by rw [List.getElem_append_left (by omega)]; exact b⟩
        · obtain rfl : p = n := by omega
          exact ⟨cursors,last,rfl,by rw [List.getElem_append_right (by omega)]; simpa [all] using walked⟩
      · have step := places_slot (nats (rows.take n).flatten) (nats rows[n]) (nats (rows.drop (n+1)).flatten) (nats cursors.val) (by
          intro id hid
          obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hid
          rw [← split]
          exact start _ (inside _ (List.getElem_mem hn) u hu))
        rw [← split,← hv] at step
        have j : nats (out ++ [here]).flatten = nats out.flatten ++ nats here := by simp [nats]
        rw [j,ov,step,List.take_succ_eq_append_getElem hn,List.flatten_append,List.length_append,List.range_add,List.map_append,
          List.map_map]
        simp [nats,Function.comp_def]
  obtain ⟨out,all,good,ov⟩ := upto rows.length (Nat.le_refl _)
  exact ⟨out,all,fun p h => held.ids p (by omega),good,by rw [ov,List.take_length]⟩

#print axioms scatter_exact
#print axioms prefixes_exact
#print axioms slot_order
#print axioms slots_perm
#print axioms walk_exact
end bald_bucket_sort
