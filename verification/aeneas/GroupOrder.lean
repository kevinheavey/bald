import ResolveLoadOrder
import LoopRounds
import Straight
import ParLaws

/-! The order in which files offer their section groups. A file with groups has a rank if the order of the command could be
wrong for it. These files share their places, the first going to the lowest rank. All others stay where they are. -/
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_resolve_load_order
variable {R : Type}

private theorem unbind {α β : Type} {m : Result α} {f : α → Result β} {out : β} (h : (m >>= f) = ok out) :
    ∃ x, m = ok x ∧ f x = ok out := by
  cases m <;> simp_all
private theorem equal {α : Type} {x y : α} (h : ok x = ok y) : x = y := by simpa using h
private theorem pushed {v w : alloc.vec.Vec Std.Usize} {x : Std.Usize} (h : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · rw [← equal h]; simp
  · simp at h
theorem slot_read {T : Type} {s : Slice T} {i : Std.Usize} {x : T} (read : Slice.index_usize s i = ok x) : s.val[i.val]? = some x := by
  by_cases inside : i.val < s.val.length
  · obtain ⟨y,run,is⟩ := Straight.result (Slice.index_usize_spec s i inside)
    rw [equal (read.symm.trans run),is]
    exact List.getElem?_eq_getElem inside
  · have : s.val[i.val]? = none := List.getElem?_eq_none (by omega)
    simp [Slice.index_usize,this] at read
private theorem got {v : alloc.vec.Vec Std.Usize} {i x : Std.Usize}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i = ok x) : v.val[i.val]? = some x :=
  slot_read (s := v.slice) h

/-- `rk` gives the ranks of the files. -/
def Ranked (inst : groups.Ranks R) (files : R) (rk : Nat → Option Nat) : Prop :=
  ∀ {i o}, inst.rank files i = ok o → o.map (·.val) = rk i.val

/-- The files in the order that Bald takes. -/
def taken (count : Nat) : Option (alloc.vec.Vec Std.Usize) → List Nat
  | none => List.range count
  | some v => v.val.map (·.val)

variable {inst : groups.Ranks R} {files : R} {rk : Nat → Option Nat}

private theorem rises (ranked : Ranked inst files rk) (n : Nat) : ∀ {a b : Std.Usize} {p : Std.U32}, b.val - a.val = n → a.val ≤ b.val →
    groups.forward_loop inst ⟨a,b⟩ files p = ok true →
    (∀ i x, a.val ≤ i → i < b.val → rk i = some x → p.val < x) ∧
      ∀ i j x y, a.val ≤ i → i < j → j < b.val → rk i = some x → rk j = some y → x < y := by
  induction n with
  | zero => intro a b p left le _; exact ⟨fun i x h h' => by omega,fun i j x y h h' h'' => by omega⟩
  | succ n ih =>
    intro a b p left le ran
    obtain ⟨j,val,step⟩ := LoopRounds.number a b (by omega)
    rw [groups.forward_loop,loop.eq_1] at ran
    simp only [groups.forward_loop.body,step,bind_ok] at ran
    obtain ⟨r,body,ran⟩ := unbind ran
    obtain ⟨o,read,body⟩ := unbind body
    have here := ranked read
    cases o with
    | none =>
      simp only at body
      rw [← equal body] at ran
      obtain ⟨low,all⟩ := ih (by omega) (by omega) ran
      have none_ : rk a.val = none := here.symm
      refine ⟨fun i x l u e => low i x ?_ u e,fun i k x y l lt u e e' => all i k x y ?_ lt u e e'⟩
      all_goals
        rcases Nat.lt_or_eq_of_le l with h | h
        · omega
        · rw [← h,none_] at e; cases e
    | some q =>
      simp only at body
      have some_ : rk a.val = some q.val := here.symm
      split at body
      · rw [← equal body] at ran; simp at ran
      · rename_i more
        rw [← equal body] at ran
        obtain ⟨low,all⟩ := ih (by omega) (by omega) ran
        have more : p.val < q.val := by scalar_tac
        refine ⟨fun i x l u e => ?_,fun i k x y l lt u e e' => ?_⟩
        · rcases Nat.lt_or_eq_of_le l with h | h
          · have := low i x (by omega) u e; omega
          · rw [← h,some_] at e; cases e; exact more
        · rcases Nat.lt_or_eq_of_le l with h | h
          · exact all i k x y (by omega) lt u e e'
          · rw [← h,some_] at e; cases e; exact low k y (by omega) u e'

private theorem collects (ranked : Ranked inst files rk) (n : Nat) : ∀ {a b : Std.Usize} {v w : alloc.vec.Vec Std.Usize}, b.val - a.val = n → a.val ≤ b.val →
    v.val.map (·.val) = (List.range a.val).filter (fun i => (rk i).isSome) → groups.ranked_loop inst ⟨a,b⟩ files v = ok w →
    w.val.map (·.val) = ((List.range b.val).filter fun i => (rk i).isSome) ∧
      ∀ i : Std.Usize, a.val ≤ i.val → i.val < b.val → ∃ o, inst.rank files i = ok o := by
  induction n with
  | zero =>
    intro a b v w left le inv ran
    have done_ := LoopRounds.noNumber a b (by omega)
    rw [groups.ranked_loop,LoopRounds.last (y := v) (by simp [groups.ranked_loop.body,done_])] at ran
    rw [← equal ran]
    exact ⟨by rw [show b.val = a.val by omega]; exact inv,fun i l u => by omega⟩
  | succ n ih =>
    intro a b v w left le inv ran
    obtain ⟨j,val,step⟩ := LoopRounds.number a b (by omega)
    rw [groups.ranked_loop,loop.eq_1] at ran
    simp only [groups.ranked_loop.body,step,bind_ok] at ran
    obtain ⟨r,body,ran⟩ := unbind ran
    obtain ⟨o,read,body⟩ := unbind body
    have here := ranked read
    have more : ∀ i : Std.Usize, a.val ≤ i.val → i.val < b.val → (j.val ≤ i.val → ∃ o, inst.rank files i = ok o) →
        ∃ o, inst.rank files i = ok o := by
      intro i l u later
      by_cases same : i = a
      · exact ⟨o,same ▸ read⟩
      · exact later (by have : i.val ≠ a.val := fun h => same (UScalar.eq_of_val_eq h); omega)
    split at body
    · rename_i yes
      obtain ⟨v1,push,body⟩ := unbind body
      rw [← equal body] at ran
      refine (fun h => ⟨h.1,fun i l u => more i l u fun l' => h.2 i l' u⟩) (ih (by omega) (by omega) ?_ ran)
      have : (rk a.val).isSome = true := by rw [← here,Option.isSome_map]; exact yes
      rw [pushed push,List.map_append,inv,val,List.range_succ,List.filter_append]
      simp [this]
    · rename_i no
      rw [← equal body] at ran
      refine (fun h => ⟨h.1,fun i l u => more i l u fun l' => h.2 i l' u⟩) (ih (by omega) (by omega) ?_ ran)
      have : (rk a.val).isSome = false := by rw [← here,Option.isSome_map]; simpa using no
      rw [inv,val,List.range_succ,List.filter_append]
      simp [this]

private theorem earlier {l : List Std.Usize} (up : l.Pairwise fun a b => a.val < b.val) {a b : Std.Usize} (ma : a ∈ l) (mb : b ∈ l)
    (lt : a.val < b.val) : [a,b].Sublist l := by
  induction l with
  | nil => cases ma
  | cons c l ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp up
    rcases List.mem_cons.mp ma with rfl | ma
    · rcases List.mem_cons.mp mb with rfl | mb
      · omega
      · exact (List.singleton_sublist.mpr mb).cons_cons _
    · rcases List.mem_cons.mp mb with same | mb
      · rw [same] at lt; have := first _ ma; omega
      · exact (ih rest ma mb).cons _

private theorem crossed {l : List Std.Usize} (once : l.Nodup) {a b : Std.Usize} (one : [a,b].Sublist l) (two : [b,a].Sublist l) : False := by
  induction l with
  | nil => cases one
  | cons c l ih =>
    obtain ⟨new,rest⟩ := List.nodup_cons.mp once
    cases one with
    | cons _ one =>
      cases two with
      | cons _ two => exact ih rest one two
      | cons_cons _ _ => exact new (one.subset (by simp))
    | cons_cons _ one =>
      cases two with
      | cons _ two => exact new (two.subset (by simp))
      | cons_cons _ _ => exact new (one.subset (by simp))

/-- The first of two files with a rank: the lower rank, and then the order of the command. -/
def Before (rk : Nat → Option Nat) (a b : Nat) : Prop := ∀ x y, rk a = some x → rk b = some y → x < y ∨ (x = y ∧ a < b)

private theorem sorts (ranked : Ranked inst files rk) {s : Slice Std.Usize} {v : alloc.vec.Vec Std.Usize}
    (reads : ∀ i ∈ s.val, ∃ o, inst.rank files i = ok o) (up : s.val.Pairwise fun a b => a.val < b.val)
    (ran : groups.by_rank inst files s = ok v) : v.val.Perm s.val ∧ v.val.Pairwise fun a b => Before rk a.val b.val := by
  obtain ⟨c,copy,same⟩ := Straight.result (alloc.slice.Slice.to_vec_spec core.clone.CloneUsize s (fun _ _ => rfl))
  obtain ⟨out,sort,is⟩ := ParLaws.stable_ok (s := s) (ParLaws.order_nat (fun i : Std.Usize => (rk i.val).getD 0)
    (cmp := fun a b => do
      let (x,_) ← (groups.by_rank.closure.Insts.CoreOpsFunctionFnMutTupleShared3UsizeU32 inst).call_mut files a
      let (y,_) ← (groups.by_rank.closure.Insts.CoreOpsFunctionFnMutTupleShared3UsizeU32 inst).call_mut files b
      core.cmp.OrdU32.cmp x y)
    fun a ha b hb => by
      obtain ⟨x,ex⟩ := reads a ha
      obtain ⟨y,ey⟩ := reads b hb
      have hx := ranked ex
      have hy := ranked ey
      simp only [groups.by_rank.closure.Insts.CoreOpsFunctionFnMutTupleShared3UsizeU32.call_mut,ex,ey,bind_ok]
      rw [← hx,← hy]
      cases x <;> cases y <;>
        simp [lift,liftFun2,core.option.Option.unwrap_or,core.cmp.impls.OrdU32.cmp])
  have whole : groups.by_rank inst files s = ok ⟨out⟩ := by
    unfold groups.by_rank
    subst same
    rw [copy]
    simp only [bind_ok,alloc.vec.Vec.deref_mut,lift,alloc.slice.Slice.sort_by_key]
    dsimp only at sort ⊢
    change Std.bind (bald_par.sort.stable _ c.slice) (fun t => ok (⟨t⟩ : alloc.vec.Vec Std.Usize)) = _
    rw [sort]
    exact bind_ok _ _
  have v_ : v.val = out.val := by rw [← equal (whole.symm.trans ran)]; rfl
  rw [v_,is]
  refine ⟨List.mergeSort_perm _ _,?_⟩
  have low := ParLaws.mergeSort_ordered (xs := s.val) (below := fun a b => decide ((rk a.val).getD 0 < (rk b.val).getD 0))
    (by simp; omega) (by simp; omega)
  have once : s.val.Nodup := up.imp fun h e => by rw [e] at h; omega
  have perm := List.mergeSort_perm s.val fun a b => !decide ((rk b.val).getD 0 < (rk a.val).getD 0)
  refine List.pairwise_iff_forall_sublist.mpr fun {a b} two x y ex ey => ?_
  have le : x ≤ y := by simpa [ex,ey] using List.pairwise_iff_forall_sublist.mp low two
  rcases Nat.lt_or_eq_of_le le with lt | eq
  · exact .inl lt
  refine .inr ⟨eq,?_⟩
  by_contra no
  have ne : a ≠ b := by
    have := (perm.nodup_iff.mpr once).sublist two
    simpa using this
  have lt : b.val < a.val := by
    have : a.val ≠ b.val := fun h => ne (UScalar.eq_of_val_eq h)
    omega
  have back := List.pair_sublist_mergeSort (le := fun a b : Std.Usize => !decide ((rk b.val).getD 0 < (rk a.val).getD 0))
    (by simp; omega) (by simp; omega) (a := b) (b := a) (by simp [ex,ey,eq])
    (earlier up (perm.mem_iff.mp (two.subset (by simp))) (perm.mem_iff.mp (two.subset (by simp))) lt)
  exact crossed (perm.nodup_iff.mpr once) two back

/-- What the last loop has put in order. -/
private structure Woven (rk : Nat → Option Nat) (members : List Nat) (a next : Nat) (order : List Nat) : Prop where
  size : order.length = a
  ranked : order.filter (fun i => (rk i).isSome) = members.take next
  others : order.filter (fun i => (rk i).isNone) = (List.range a).filter fun i => (rk i).isNone
  stay : ∀ i < a, rk i = none → order[i]? = some i
  next : next = ((List.range a).filter fun i => (rk i).isSome).length

private theorem weaves {slots members : alloc.vec.Vec Std.Usize} {count : Nat}
    (mine : slots.val.map (·.val) = (List.range count).filter fun i => (rk i).isSome) (perm : members.val.Perm slots.val) (n : Nat) :
    ∀ {a b next : Std.Usize} {order out : alloc.vec.Vec Std.Usize}, b.val - a.val = n → a.val ≤ b.val → b.val = count →
    Woven rk (members.val.map (·.val)) a.val next.val (order.val.map (·.val)) → groups.read_order_loop ⟨a,b⟩ slots members order next = ok out →
    ∃ k, Woven rk (members.val.map (·.val)) b.val k (out.val.map (·.val)) := by
  have some_ : ∀ x ∈ members.val.map (·.val), (rk x).isSome = true := by
    intro x m
    have := (perm.map (·.val)).mem_iff.mp m
    rw [mine] at this
    exact (List.mem_filter.mp this).2
  induction n with
  | zero =>
    intro a b next order out left le whole inv ran
    have done_ := LoopRounds.noNumber a b (by omega)
    rw [groups.read_order_loop,LoopRounds.last (y := order) (by simp [groups.read_order_loop.body,done_])] at ran
    rw [← equal ran,show b.val = a.val by omega]; exact ⟨_,inv⟩
  | succ n ih =>
    intro a b next order out left le whole inv ran
    obtain ⟨j,val,step⟩ := LoopRounds.number a b (by omega)
    rw [groups.read_order_loop,loop.eq_1] at ran
    simp only [groups.read_order_loop.body,step,bind_ok] at ran
    obtain ⟨r,body,ran⟩ := unbind ran
    -- The next slot is the next file with a rank.
    have split : (List.range count).filter (fun i => (rk i).isSome) = (List.range a.val).filter (fun i => (rk i).isSome) ++
        (List.range' a.val (count - a.val)).filter fun i => (rk i).isSome := by
      rw [← List.filter_append]
      congr 1
      rw [List.range_eq_range',List.range_eq_range',show count = a.val + (count - a.val) by omega,← List.range'_append_1]
      simp
    have behind : (slots.val.map (·.val)).drop next.val = (List.range' a.val (count - a.val)).filter fun i => (rk i).isSome := by
      rw [mine,split,inv.next,List.drop_left]
    have head : List.range' a.val (count - a.val) = a.val :: List.range' (a.val+1) (count - a.val - 1) := by
      rw [show count - a.val = (count - a.val - 1) + 1 by omega,List.range'_succ]; simp
    rw [head,List.filter_cons] at behind
    have keep {order1 : alloc.vec.Vec Std.Usize} (none_ : rk a.val = none) (push : alloc.vec.Vec.push order a = ok order1) :
        Woven rk (members.val.map (·.val)) j.val next.val (order1.val.map (·.val)) := by
      have p : order1.val.map (·.val) = order.val.map (·.val) ++ [a.val] := by rw [pushed push,List.map_append]; rfl
      constructor
      · rw [p,List.length_append,inv.size,val]; rfl
      · rw [p,List.filter_append,inv.ranked]; simp [none_]
      · rw [p,List.filter_append,inv.others,val,List.range_succ,List.filter_append]
      · intro i lt e
        rw [p]
        by_cases same : i = a.val
        · subst same; rw [List.getElem?_append_right (by rw [inv.size]),inv.size]; simp
        · rw [List.getElem?_append_left (by rw [inv.size]; omega)]; exact inv.stay i (by omega) e
      · rw [val,List.range_succ,List.filter_append,inv.next]; simp [none_]
    have rankless (no : ∀ x, (slots.val.map (·.val))[next.val]? = some x → x ≠ a.val) : rk a.val = none := by
      by_contra some_
      have some_ : (rk a.val).isSome = true := by cases h : rk a.val <;> simp_all
      rw [some_,ite_eq_left rfl] at behind
      have : (slots.val.map (·.val))[next.val]? = some a.val := by
        have := congrArg (·[0]?) behind
        simpa [List.getElem?_drop] using this
      exact no _ this rfl
    split at body
    · rename_i room
      obtain ⟨s,read,body⟩ := unbind body
      have at_ := got read
      have at_' : (slots.val.map (·.val))[next.val]? = some s.val := by rw [List.getElem?_map,at_]; rfl
      split at body
      · rename_i hit
        obtain ⟨x,member,body⟩ := unbind body
        obtain ⟨order1,push,body⟩ := unbind body
        obtain ⟨next1,more,body⟩ := unbind body
        rw [← equal body] at ran
        have x_ : (members.val.map (·.val))[next.val]? = some x.val := by rw [List.getElem?_map,got member]; rfl
        have ranks := some_ _ (List.mem_of_getElem? x_)
        have mine_ : (rk a.val).isSome = true := by
          have : s.val ∈ slots.val.map (·.val) := List.mem_of_getElem? at_'
          rw [mine] at this
          have := (List.mem_filter.mp this).2
          rwa [hit] at this
        have room_ : next.val + 1 ≤ Std.Usize.max := by
          have := (List.getElem?_eq_some_iff.mp at_).1
          have := slots.property; omega
        obtain ⟨z,run,wrap,is⟩ := Straight.plusSize next 1#usize (by simpa using room_)
        have next_ : next1.val = next.val + 1 := by
          first
            | (rw [equal (more.symm.trans run),is]; rfl)
            | (rw [← equal more,wrap,is]; rfl)
        have p : order1.val.map (·.val) = order.val.map (·.val) ++ [x.val] := by rw [pushed push,List.map_append]; rfl
        refine ih (by omega) (by omega) whole ?_ ran
        have no : (rk x.val).isNone = false := by cases h : rk x.val <;> simp_all
        have no' : (rk a.val).isNone = false := by cases h : rk a.val <;> simp_all
        constructor
        · rw [p,List.length_append,inv.size,val]; rfl
        · rw [p,List.filter_append,inv.ranked,next_,List.take_add_one,x_]; simp [ranks]
        · rw [p,List.filter_append,inv.others,val,List.range_succ,List.filter_append]; simp [no,no']
        · intro i lt e
          have ne : i ≠ a.val := fun h => by rw [h] at e; simp [e] at mine_
          rw [p,List.getElem?_append_left (by rw [inv.size]; omega)]; exact inv.stay i (by omega) e
        · rw [next_,val,List.range_succ,List.filter_append,inv.next]; simp [mine_]
      · rename_i miss
        obtain ⟨order1,push,body⟩ := unbind body
        rw [← equal body] at ran
        refine ih (by omega) (by omega) whole (keep (rankless fun x e => ?_) push) ran
        rw [at_'] at e; cases e
        exact fun h => miss (UScalar.eq_of_val_eq h)
    · rename_i full
      obtain ⟨order1,push,body⟩ := unbind body
      rw [← equal body] at ran
      refine ih (by omega) (by omega) whole (keep (rankless fun x e => ?_) push) ran
      have := (List.getElem?_eq_some_iff.mp e).1
      have : slots.val.length ≤ next.val := by simp [alloc.vec.Vec.len] at full; scalar_tac
      simp at *; omega

/-- Bald takes every file once. Those with a rank come in the order of their ranks, and the others keep their places. -/
theorem read_ordered (ranked : Ranked inst files rk) {count : Std.Usize} {r}
    (ran : groups.read_order inst files count = ok r) :
    (taken count.val r).Perm (List.range count.val) ∧
      ((taken count.val r).filter fun i => (rk i).isSome).Pairwise (Before rk) ∧
      ∀ i < count.val, rk i = none → (taken count.val r)[i]? = some i := by
  unfold groups.read_order at ran
  obtain ⟨b,forward,ran⟩ := unbind ran
  split at ran
  · rename_i yes
    subst yes
    rw [← equal ran]
    obtain ⟨_,all⟩ := rises ranked _ rfl (by simp) forward
    refine ⟨.refl _,?_,fun i lt _ => by simp [taken,lt]⟩
    refine List.Pairwise.filter _ (List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range)
    intro i j _ mj lt x y ex ey
    exact .inl (all i j x y (by simp) lt (List.mem_range.mp mj) ex ey)
  · obtain ⟨slots,first,ran⟩ := unbind ran
    simp only at ran
    obtain ⟨members,second,ran⟩ := unbind ran
    obtain ⟨order,third,ran⟩ := unbind ran
    rw [← equal ran]
    obtain ⟨mine,reads⟩ := collects ranked _ rfl (by simp) (by simp [alloc.vec.Vec.new]) first
    obtain ⟨perm,sorted⟩ := sorts ranked (fun i m => reads i (by simp) (by
      have : i.val ∈ slots.val.map (·.val) := List.mem_map_of_mem (by simpa [alloc.vec.Vec.deref] using m)
      rw [mine] at this; simpa using (List.mem_filter.mp this).1)) (by
      have : (slots.val.map (·.val)).Pairwise (· < ·) := by rw [mine]; exact List.pairwise_lt_range.filter _
      simpa [alloc.vec.Vec.deref,List.pairwise_map] using this) second
    have perm : members.val.Perm slots.val := by simpa [alloc.vec.Vec.deref] using perm
    obtain ⟨k,woven⟩ := weaves mine perm _ rfl (by simp) rfl ⟨by simp [alloc.vec.Vec.with_capacity],by simp [alloc.vec.Vec.with_capacity],
      by simp [alloc.vec.Vec.with_capacity],fun i lt => by simp at lt,by simp⟩ third
    have whole : (members.val.map (·.val)).take k = members.val.map (·.val) := by
      refine List.take_of_length_le ?_
      rw [woven.next,← mine,List.length_map,List.length_map,perm.length_eq]
    have ranks := woven.ranked
    rw [whole] at ranks
    refine ⟨?_,?_,woven.stay⟩
    · change (order.val.map (·.val)).Perm _
      have parts (l : List Nat) : l.Perm ((l.filter fun i => (rk i).isSome) ++ l.filter fun i => (rk i).isNone) := by
        have := (List.filter_append_perm (fun i => (rk i).isSome) l).symm
        simpa [Option.not_isSome] using this
      refine (parts _).trans (.trans ?_ (parts _).symm)
      rw [ranks,woven.others,← mine]
      exact (perm.map _).append_right _
    · change ((order.val.map (·.val)).filter _).Pairwise _
      rw [ranks,List.pairwise_map]; exact sorted

#print axioms read_ordered
end bald_resolve_load_order
