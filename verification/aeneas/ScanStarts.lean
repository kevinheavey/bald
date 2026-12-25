import ResolveScanOrder
import PartialLoop
import LoopRounds
import LinkResolveContest

/-! Where each archive starts in the inputs (`archive_starts`), and that the ranks and starts give the places of the command. -/
open Aeneas Aeneas.Std Result ControlFlow bald_resolve_scan_order
open PartialLoop
open LinkResolve (Place)
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace ScanStarts

private theorem ok_inj {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

/-- Two inputs in a row are members of one archive: they have its name and its rank. -/
def Joined {α : Type} (rank : Nat → Nat) (arch : Nat → Option α) (i : Nat) : Prop :=
  (∃ a, arch i = some a ∧ arch (i + 1) = some a) ∧ rank i = rank (i + 1)

open Classical in
/-- The first member of the archive of an input. -/
noncomputable def startsOf {α : Type} (rank : Nat → Nat) (arch : Nat → Option α) : Nat → Nat
  | 0 => 0
  | i + 1 => if Joined rank arch i then startsOf rank arch i else i + 1

theorem starts_le {α : Type} (rank : Nat → Nat) (arch : Nat → Option α) : ∀ i, startsOf rank arch i ≤ i
  | 0 => Nat.le_refl _
  | i + 1 => by
    unfold startsOf
    split
    · exact Nat.le_succ_of_le (starts_le rank arch i)
    · exact Nat.le_refl _

def rankAt (l : List Std.U32) (i : Nat) : Nat := (l[i]?.map (·.val)).getD 0

private theorem same_pair (a b : Str) (r s : Std.U32) {out : Bool}
    (h : core.tuple.PartialEqPair.eq (core.cmp.PartialEqShared core.cmp.PartialEqStr) core.cmp.PartialEqU32 (a,r) (b,s) = ok out) :
    out = true ↔ a = b ∧ r = s := by
  unfold core.tuple.PartialEqPair.eq at h
  obtain ⟨x,h1,h⟩ := bound h
  have h1 : ok (decide (a = b)) = ok x := h1
  cases ok_inj h1
  by_cases e : a = b
  · simp only [e,decide_true,ite_true] at h
    have h : ok (decide (r = s)) = ok out := h
    rw [← ok_inj h]; simp [e]
  · simp only [e,decide_false,Bool.false_eq_true,ite_false] at h
    rw [← ok_inj h]; simp [e]

/-- The next item of a list. -/
private theorem one_next {α : Type} {s : Slice α} {k : Nat} {c : Std.Usize} {y}
    (run : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter α) ⟨⟨s,k⟩,c⟩ = ok y) :
    match s.val[k]? with
    | some x => ∃ c' : Std.Usize, y = (some (c,x),⟨⟨s,k+1⟩,c'⟩) ∧ c'.val = c.val + 1
    | none => y.1 = none := by
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next at run
  obtain ⟨⟨o,i⟩,step,run⟩ := bound run
  change core.slice.iter.IteratorSliceIter.next ⟨s,k⟩ = _ at step
  cases rest : s.val.drop k with
  | cons x xs =>
    have here : s.val[k]? = some x := by rw [← List.head?_drop,rest]; rfl
    rw [(LoopRounds.item s k x xs rest).1] at step
    rw [here]
    cases ok_inj step
    obtain ⟨c',sum,run⟩ := bound run
    cases ok_inj run
    refine ⟨c',rfl,?_⟩
    have := UScalar.add_equiv c 1#usize
    rw [sum] at this
    simpa using this.2.1
  | nil =>
    have here : s.val[k]? = none := List.getElem?_eq_none_iff.mpr (List.drop_eq_nil_iff.mp rest)
    rw [LoopRounds.noItem s k rest] at step
    rw [here]
    cases ok_inj step
    cases ok_inj run
    rfl

private theorem push_val {α : Type} {v w : alloc.vec.Vec α} {x : α} (h : v.push x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases ok_inj h; simp
  · simp at h

/-- `archive_starts` finds them. `arch` is what the function `f` returns: the archive of each lazy member. -/
theorem starts_exact {F : Type} (inst : core.ops.function.Fn F Std.Usize (Option Str)) {f : F} {rank : Slice Std.U32} {arch : Nat → Option Str}
    (calls : ∀ i : Std.Usize, i.val < rank.val.length → inst.call f i = ok (arch i.val)) (small : rank.val.length ≤ 2^32) {v : alloc.vec.Vec Std.U32}
    (run : archive_starts inst rank f = ok v) :
    v.val.length = rank.val.length ∧ ∀ i, i < rank.val.length → rankAt v.val i = startsOf (rankAt rank.val) arch i := by
  unfold archive_starts at run
  obtain ⟨i1,h1,run⟩ := bound run
  cases ok_inj (show ok (⟨rank,0⟩ : core.slice.iter.Iter Std.U32) = ok i1 from h1)
  obtain ⟨en,h2,run⟩ := bound run
  cases ok_inj (show ok (⟨⟨rank,0⟩,0#usize⟩ : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Std.U32)) = ok en from h2)
  unfold archive_starts_loop at run
  refine Gives.loops (fun st => ∃ (k : Nat) (c : Std.Usize), st.1 = ⟨⟨rank,k⟩,c⟩ ∧ c.val = k ∧ k ≤ rank.val.length ∧ st.2.1.val.length = k ∧
      (∀ i, i < k → rankAt st.2.1.val i = startsOf (rankAt rank.val) arch i) ∧
      st.2.2 = (if k = 0 then none else (arch (k - 1)).bind fun a => rank.val[k - 1]?.map fun r => (a,r)))
    (post := fun v => v.val.length = rank.val.length ∧ ∀ i, i < rank.val.length → rankAt v.val i = startsOf (rankAt rank.val) arch i)
    ?_ ⟨0,_,rfl,rfl,Nat.zero_le _,by simp [alloc.vec.Vec.with_capacity],by simp,rfl⟩ _ run
  rintro ⟨_,start,previous⟩ ⟨k,c,rfl,ec,le,len,done_,prev⟩ r step
  dsimp only at len done_ prev step
  unfold archive_starts_loop.body at step
  obtain ⟨⟨o,it⟩,next,step⟩ := bound step
  have next := one_next next
  cases found : rank.val[k]? with
  | none =>
    rw [found] at next
    dsimp only at next
    subst next
    cases ok_inj step
    have : k = rank.val.length := Nat.le_antisymm le (List.getElem?_eq_none_iff.mp found)
    exact ⟨by rw [len,this],fun i hi => done_ i (by omega)⟩
  | some q =>
    rw [found] at next
    obtain ⟨c',eq,ec'⟩ := next
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp found
    simp only [uncurry] at step
    obtain ⟨o1,h3,step⟩ := bound step
    cases ok_inj ((calls c (by omega)).symm.trans h3)
    obtain ⟨this_,h4,step⟩ := bound step
    have is : this_ = (arch c.val).map fun a => (a,q) := by
      cases e : arch c.val with
      | none => rw [e] at h4; exact (ok_inj h4).symm
      | some a =>
        rw [e] at h4
        simp only [core.option.Option.map,archive_starts.closure.Insts.CoreOpsFunctionFnOnceTupleShared1StrPairShared2StrU32.call_once] at h4
        obtain ⟨_,h4',h4⟩ := bound h4
        cases ok_inj h4'
        exact (ok_inj h4).symm
    subst is
    obtain ⟨⟨it2,first⟩,h5,step⟩ := bound step
    obtain ⟨start',h6,step⟩ := bound step
    cases ok_inj step
    have cast : (UScalar.cast .U32 c).val = k := by
      rw [UScalar.cast_val_eq,ec]
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le lt small)
    -- The entry that is written.
    have entry : it2 = ⟨⟨rank,k+1⟩,c'⟩ ∧ first.val = startsOf (rankAt rank.val) arch k := by
      -- It starts here unless it goes on with the archive of the input before.
      have fresh (h : ok (UScalar.cast .U32 c) = ok first) (no : ∀ j, k = j + 1 → ¬Joined (rankAt rank.val) arch j) : first.val = startsOf (rankAt rank.val) arch k := by
        rw [← ok_inj h,cast]
        cases k with
        | zero => rfl
        | succ j => rw [startsOf]; exact (ite_eq_right (no j rfl)).symm
      rw [ec] at h5
      cases ea : arch k with
      | none =>
        rw [ea] at h5
        obtain ⟨f1,h,h5⟩ := bound h5
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_inj h5)
        exact ⟨rfl,fresh h fun j e ⟨⟨a,_,h⟩,_⟩ => by rw [← e,ea] at h; cases h⟩
      | some a =>
        rw [ea] at h5
        cases k with
        | zero =>
          rw [ite_eq_left rfl] at prev
          subst prev
          obtain ⟨f1,h,h5⟩ := bound h5
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_inj h5)
          exact ⟨rfl,fresh h fun j e => by omega⟩
        | succ j =>
          obtain ⟨r,hr⟩ : ∃ r, rank.val[j]? = some r := ⟨_,List.getElem?_eq_getElem (by omega)⟩
          rw [ite_eq_right (by omega),Nat.add_sub_cancel,hr] at prev
          cases eb : arch j with
          | none =>
            rw [eb] at prev
            subst prev
            obtain ⟨f1,h,h5⟩ := bound h5
            obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_inj h5)
            exact ⟨rfl,fresh h fun i e ⟨⟨_,h,_⟩,_⟩ => by cases Nat.succ.inj e; rw [eb] at h; cases h⟩
          | some b =>
            rw [eb] at prev
            subst prev
            obtain ⟨x,h7,h5⟩ := bound h5
            have same := same_pair _ _ _ _ h7
            obtain ⟨f1,h8,h5⟩ := bound h5
            obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_inj h5)
            have ranks : rankAt rank.val j = rankAt rank.val (j+1) ↔ q = r := by
              unfold rankAt; rw [hr,found]
              exact ⟨fun h => (UScalar.eq_equiv _ _).mpr (by simpa using h.symm),fun h => by rw [h]⟩
            refine ⟨rfl,?_⟩
            cases x with
            | false =>
              refine fresh h8 fun i e ⟨⟨z,h1,h2⟩,h3⟩ => ?_
              cases Nat.succ.inj e
              rw [eb] at h1; rw [ea] at h2; cases h1; cases h2
              exact absurd (same.mpr ⟨rfl,ranks.mp h3⟩) (by decide)
            | true =>
              obtain ⟨rfl,eq⟩ := same.mp rfl
              obtain ⟨i1,h9,h8⟩ := bound h8
              have back : i1.val = j := by
                obtain ⟨z,checked,wraps,ez⟩ := Straight.minusSize c 1#usize (by have : (1#usize : Std.Usize).val = 1 := rfl; omega)
                have : z = i1 := by first | exact ok_inj (checked.symm.trans h9) | exact ok_inj ((congrArg ok wraps).symm.trans h9)
                have one : (1#usize : Std.Usize).val = 1 := rfl
                rw [← this,ez,ec,one]; rfl
              have at_ : start.val[j]? = some f1 := by
                simp only [alloc.vec.Vec.index,core.slice.index.Usize.index,Slice.index_usize] at h8
                split at h8
                · simp at h8
                · rename_i h
                  rw [← ok_inj h8,← back]; exact h
              rw [startsOf,ite_eq_left ⟨⟨a,eb,ea⟩,ranks.mpr eq⟩,← done_ j (by omega)]
              unfold rankAt; rw [at_]; rfl
    obtain ⟨rfl,entry⟩ := entry
    have size := push_val h6
    refine ⟨k+1,c',rfl,by omega,lt,by rw [size]; simp [len],fun i hi => ?_,?_⟩
    · dsimp only
      rw [size]
      by_cases last : i = k
      · subst last
        have : rankAt (start.val ++ [first]) i = first.val := by
          unfold rankAt
          rw [List.getElem?_append_right (by omega),len,Nat.sub_self]; rfl
        rw [this]; exact entry
      · unfold rankAt
        rw [List.getElem?_append_left (by omega)]
        exact done_ i (by omega)
    · dsimp only
      rw [ite_eq_right (by omega),Nat.add_sub_cancel,ec,found]
      cases arch k <;> rfl
#print axioms starts_exact

abbrev Walk := core.iter.adapters.enumerate.Enumerate (core.slice.iter.IterMut Std.U32)

/-- The next rank, and what a change to it does. -/
private theorem walk_next {iter : Walk} {y} (h : core.iter.adapters.enumerate.IteratorEnumerate.next_mut (core.iter.traits.iterator.IteratorSliceIterMut Std.U32) iter = ok y) :
    (∀ q, iter.iter.slice.val[iter.iter.i]? = some q → y.1 = some (iter.count,q) ∧ y.2.1.iter = { iter.iter with i := iter.iter.i + 1 } ∧
      y.2.1.count.val = iter.count.val + 1 ∧ ∀ (e : Walk) c x, (y.2.2 e (some (c,x))).iter.slice.val = e.iter.slice.val.set iter.iter.i x) ∧
    (iter.iter.slice.val[iter.iter.i]? = none → y.1 = none ∧ y.2.1.iter = iter.iter ∧ ∀ e : Walk, y.2.2 e none = e) := by
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next_mut at h
  obtain ⟨⟨o,rest,back⟩,step,h⟩ := bound h
  change core.slice.iter.IteratorIterMut.next iter.iter = _ at step
  unfold core.slice.iter.IteratorIterMut.next at step
  constructor
  · intro q found
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp found
    have lt' : iter.iter.i < iter.iter.slice.len.val := by simpa using lt
    rw [dite_eq_left lt'] at step
    simp only [Result.ok.injEq,Prod.mk.injEq] at step
    obtain ⟨rfl,rfl,rfl⟩ := step
    obtain ⟨n,sum,h⟩ := bound h
    have en : n.val = iter.count.val + 1 := by
      have := UScalar.add_equiv iter.count 1#usize
      rw [sum] at this
      simpa using this.2.1
    simp only [Result.ok.injEq] at h
    subst h
    refine ⟨?_,rfl,en,fun e c x => ?_⟩
    · dsimp only
      rw [← eq]
      rfl
    · simp [Slice.setAtNat]
  · intro none_
    have past := List.getElem?_eq_none_iff.mp none_
    have past' : ¬iter.iter.i < iter.iter.slice.len.val := by simpa using past
    rw [dite_eq_right past'] at step
    simp only [Result.ok.injEq,Prod.mk.injEq] at step
    obtain ⟨rfl,rfl,rfl⟩ := step
    cases ok_inj (show ok (none,(⟨iter.iter,iter.count⟩ : Walk),_) = ok y from h)
    exact ⟨rfl,rfl,fun _ => rfl⟩

/-- Ranks that are all known stay. -/
theorem known_ranks {rank rank' : Slice Std.U32} (some_ : rank.val ≠ []) (known : ∀ r ∈ rank.val, r.val ≠ 0) (run : complete_ranks rank = ok rank') :
    rank'.val = rank.val := by
  unfold complete_ranks at run
  obtain ⟨i,h1,run⟩ := bound run
  cases ok_inj (show ok (⟨rank,0⟩ : core.slice.iter.Iter Std.U32) = ok i from h1)
  obtain ⟨⟨b,_⟩,h2,run⟩ := bound run
  have all_ := core.slice.iter.IteratorSliceIter.all_eq complete_ranks.closure.Insts.CoreOpsFunctionFnMutTupleShared1U32Bool () (fun x => decide (x = 0#u32))
    (fun _ => rfl) rank 0
  have no : b = false := by
    obtain ⟨rfl,_⟩ := Prod.mk.inj (ok_inj (all_.symm.trans h2))
    obtain ⟨r,l,e⟩ := List.exists_cons_of_ne_nil some_
    rw [List.drop_zero,e,List.all_cons]
    have : r ≠ 0#u32 := fun h => known r (by rw [e]; simp) (by rw [h]; rfl)
    simp [this]
  subst no
  have run : derive_unknown_ranks rank = ok rank' := run
  unfold derive_unknown_ranks at run
  obtain ⟨_,_,run⟩ := bound run
  obtain ⟨_,_,run⟩ := bound run
  obtain ⟨next,_,run⟩ := bound run
  obtain ⟨⟨im,back1⟩,h3,run⟩ := bound run
  cases ok_inj (show ok ((⟨rank,0⟩ : core.slice.iter.IterMut Std.U32),fun it : core.slice.iter.IterMut Std.U32 => it.slice) = ok (im,back1) from h3)
  obtain ⟨⟨it,back2⟩,h4,run⟩ := bound run
  cases ok_inj (show ok ((⟨⟨rank,0⟩,0#usize⟩ : Walk),core.iter.adapters.enumerate.Enumerate.iter) = ok (it,back2) from h4)
  obtain ⟨⟨e,back3⟩,h5,run⟩ := bound run
  cases ok_inj run
  unfold derive_unknown_ranks_loop1 at h5
  refine Gives.loops (fun st : Walk × (Walk → Walk) × Option Std.U32 => st.1.iter.slice = rank ∧ ∀ e : Walk, e.iter.slice.val = rank.val → (st.2.1 e).iter.slice.val = rank.val)
    (post := fun z : Walk × (Walk → Walk) => (z.2 z.1).iter.slice.val = rank.val) ?_ ⟨rfl,fun _ h => h⟩ _ h5
  rintro ⟨iter,back,previous⟩ ⟨same,gives⟩ r step
  dsimp only at same gives step
  unfold derive_unknown_ranks_loop1.body at step
  obtain ⟨⟨o,iter1,change_⟩,h6,step⟩ := bound step
  obtain ⟨more,stop⟩ := walk_next h6
  rw [same] at more stop
  cases found : rank.val[iter.iter.i]? with
  | none =>
    obtain ⟨e1,e2,e3⟩ := stop found
    dsimp only at e1 e2 e3
    subst e1
    cases ok_inj step
    dsimp only
    rw [e3]
    exact gives _ (by rw [e2,same])
  | some q =>
    obtain ⟨e1,e2,_,e4⟩ := more q found
    dsimp only at e1 e2 e4
    subst e1
    have ne : q ≠ 0#u32 := fun h => known q (List.mem_of_getElem? found) (by rw [h]; rfl)
    simp only [uncurry,bne_iff_ne,ne_eq,ne,not_false_eq_true,ite_true] at step
    cases ok_inj step
    refine ⟨by dsimp only; rw [e2]; exact same,fun e he => ?_⟩
    dsimp only
    refine gives _ ?_
    rw [e4,he]
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp found
    rw [← eq,List.set_getElem_self]
#print axioms known_ranks

/-- The inputs lie in the order of the command, and two in a row with one rank are on one shelf exactly if they are members of one archive. -/
structure Laid {α : Type} (n : Nat) (rank : Nat → Nat) (arch : Nat → Option α) (place : Nat → Place) : Prop where
  order : ∀ i j, i < n → j < n → (i < j ↔ (place i).Lt (place j))
  unit : ∀ i j, i < n → j < n → (rank i < rank j ↔ (place i).unit < (place j).unit)
  shelf : ∀ i, i + 1 < n → rank i = rank (i + 1) → ((∃ a, arch i = some a ∧ arch (i + 1) = some a) ↔ (place i).shelf = (place (i + 1)).shelf)

variable {α : Type} {n : Nat} {rank : Nat → Nat} {arch : Nat → Option α} {place : Nat → Place}

theorem Laid.units (h : Laid n rank arch place) {i j : Nat} (hi : i < n) (hj : j < n) : rank i = rank j ↔ (place i).unit = (place j).unit := by
  have := h.unit i j hi hj
  have := h.unit j i hj hi
  omega

/-- The archive starts on the same shelf, and all members from there on are on it. -/
theorem Laid.start (h : Laid n rank arch place) : ∀ j, j < n → (place (startsOf rank arch j)).unit = (place j).unit ∧ (place (startsOf rank arch j)).shelf = (place j).shelf ∧
    ∀ i, i ≤ j → (place i).unit = (place j).unit → (place i).shelf = (place j).shelf → startsOf rank arch i = startsOf rank arch j := by
  intro j
  induction j with
  | zero => intro _; exact ⟨rfl,rfl,fun i hi _ _ => by rw [Nat.le_zero.mp hi]⟩
  | succ j ih =>
    intro hj
    obtain ⟨u,s,all⟩ := ih (by omega)
    have near := (h.order j (j+1) (by omega) hj).mp (by omega)
    unfold Place.Lt at near
    by_cases join : Joined rank arch j
    · have e : startsOf rank arch (j+1) = startsOf rank arch j := by rw [startsOf]; exact ite_eq_left join
      have eu := (h.units (by omega) hj).mp join.2
      have es := (h.shelf j hj join.2).mp join.1
      rw [e]
      refine ⟨u.trans eu,s.trans es,fun i hi iu is => ?_⟩
      rcases Nat.lt_or_eq_of_le hi with lt | rfl
      · exact all i (by omega) (iu.trans eu.symm) (is.trans es.symm)
      · exact e
    · have e : startsOf rank arch (j+1) = j+1 := by rw [startsOf]; exact ite_eq_right join
      rw [e]
      refine ⟨rfl,rfl,fun i hi iu is => ?_⟩
      rcases Nat.lt_or_eq_of_le hi with lt | rfl
      · -- The input before would be on the shelf too.
        exfalso
        have a : i = j ∨ (place i).Lt (place j) := by
          rcases Nat.lt_or_eq_of_le (show i ≤ j by omega) with x | x
          · exact .inr ((h.order i j (by omega) (by omega)).mp x)
          · exact .inl x
        have same : (place j).unit = (place (j+1)).unit ∧ (place j).shelf = (place (j+1)).shelf := by
          rcases a with rfl | a
          · exact ⟨iu,is⟩
          · unfold Place.Lt at a; omega
        have er := (h.units (by omega) hj).mpr same.1
        exact join ⟨(h.shelf j hj er).mpr same.2,er⟩
      · exact e

/-- In one unit the starts are in the order of the shelves, and the numbers of the members in that of the rows. -/
theorem starts_shelves (h : Laid n rank arch place) {i j : Nat} (hi : i < n) (hj : j < n) (same : rank i = rank j) :
    (startsOf rank arch i < startsOf rank arch j ↔ (place i).shelf < (place j).shelf) ∧
      (startsOf rank arch i = startsOf rank arch j ↔ (place i).shelf = (place j).shelf) ∧
      (startsOf rank arch i = startsOf rank arch j → (i < j ↔ (place i).row < (place j).row)) := by
  have eu := (h.units hi hj).mp same
  have key : ∀ {i j : Nat}, i < n → j < n → (place i).unit = (place j).unit → (place i).shelf < (place j).shelf → startsOf rank arch i < startsOf rank arch j := by
    intro i j hi hj eu lt
    obtain ⟨u,s,_⟩ := h.start j hj
    have le := starts_le rank arch i
    have le' := starts_le rank arch j
    have := (h.order i (startsOf rank arch j) hi (by omega)).mpr (by unfold Place.Lt; omega)
    omega
  have equal : (place i).shelf = (place j).shelf → startsOf rank arch i = startsOf rank arch j := by
    intro es
    rcases Nat.le_total i j with le | le
    · exact (h.start j hj).2.2 i le eu es
    · exact ((h.start i hi).2.2 j le eu.symm es.symm).symm
  have a := key hi hj eu
  have b := key hj hi eu.symm
  have back : startsOf rank arch i = startsOf rank arch j → (place i).shelf = (place j).shelf := by
    intro e
    rcases Nat.lt_trichotomy (place i).shelf (place j).shelf with x | x | x
    · have := a x; omega
    · exact x
    · have := b x; omega
  refine ⟨⟨fun lt => ?_,a⟩,⟨back,equal⟩,fun e => ?_⟩
  · rcases Nat.lt_trichotomy (place i).shelf (place j).shelf with x | x | x
    · exact x
    · have := equal x; omega
    · have := b x; omega
  · have es := back e
    rw [h.order i j hi hj]
    unfold Place.Lt
    omega
#print axioms starts_shelves
end ScanStarts
