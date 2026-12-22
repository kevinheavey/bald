import Straight
import InputRank
import Aeneas.Std.IteratorTrace

/-! Archive scan ranks of any number of inputs, and their shift past script entries. -/
open Aeneas Aeneas.Std Result bald_input_rank
namespace InputRanks
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ]

/-- An input takes a new rank unless it continues the group before it. -/
def starts (groups : List Std.U32) (i : Nat) : Bool :=
  decide (i = 0 ∨ groups[i]? = some 0#u32 ∨ groups[i]? ≠ groups[i-1]?)

/-- The ranks when `prev` is the group and `rank` the rank of the last input. -/
private def walk (prev : Std.U32) (rank : Nat) : List Std.U32 → List Nat
  | [] => []
  | g :: gs =>
    let next := if g = 0#u32 ∨ g ≠ prev then rank + 1024 else rank
    next :: walk g next gs

private theorem step_size : RANK_STEP = ok 1024#u32 := by
  first
    | rw [RANK_STEP]
      rfl
    | rw [RANK_STEP]
      straight []

private theorem call (group rank : Std.U32) (x : bald_args_common.Input) (room : rank.val + 1024 ≤ Std.U32.max) :
    ∃ r : Std.U32, r.val = (if x.group = 0#u32 ∨ x.group ≠ group then rank.val + 1024 else rank.val) ∧
      core.ops.function.FnMut.dropBack scan_ranks.closure.Insts.CoreOpsFunctionFnMutTupleShared2InputU32.call_mut
        (group,rank) x = ok (r,(x.group,r)) := by
  obtain ⟨n,run,wrap,value⟩ := Straight.plus32 rank 1024#u32 room
  simp only [core.ops.function.FnMut.dropBack,scan_ranks.closure.Insts.CoreOpsFunctionFnMutTupleShared2InputU32.call_mut,
    step_size,bind_ok,uncurry]
  have value : n.val = rank.val + 1024 := value
  by_cases z : x.group = 0#u32
  · refine ⟨n,by rw [ite_eq_left (.inl z)]; exact value,?_⟩
    simp only [z,ite_true]
    first
      | simp only [run,bind_ok]
      | simp only [wrap,lift,bind_ok]
    exact bind_ok ..
  · by_cases e : x.group = group
    · refine ⟨rank,by rw [ite_eq_right (not_or.mpr ⟨z,not_not.mpr e⟩)],?_⟩
      have same : ¬ (x.group != group) = true := by simp [e]
      simp only [z,same,Bool.false_eq_true,ite_false]
      exact bind_ok ..
    · refine ⟨n,by rw [ite_eq_left (.inr e)]; exact value,?_⟩
      have other : (x.group != group) = true := by simp [e]
      simp only [z,other,ite_false,ite_true]
      first
        | simp only [run,bind_ok]
        | simp only [wrap,lift,bind_ok]
      exact bind_ok ..

open core.iter.traits.iterator

private theorem first_room {r n m : Nat} (h : r + 1024 * (n + 1) ≤ m) : r + 1024 ≤ m :=
  Nat.le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_right 1024 (Nat.succ_pos n)) r) h

private theorem next_room {r n m : Nat} (h : r + 1024 * (n + 1) ≤ m) (c : Prop) [Decidable c] :
    (if c then r + 1024 else r) + 1024 * n ≤ m := by
  by_cases h : c
  · rw [ite_eq_left h]
    omega
  · rw [ite_eq_right h]
    omega

private theorem mapped {I A B F : Type} {it : Iterator I A} (fn : core.ops.function.FnMut F A B) {i j : I} {a : A}
    {b : B} {f g : F} (step : it.next i = ok (some a,j)) (run : fn.call_mut f a = ok (b,g)) :
    (IteratorMap it fn).next ⟨i,f⟩ = ok (some b,⟨j,g⟩) := by
  simp [core.iter.adapters.map.Map.next,step,run]

private theorem ended {I A B F : Type} {it : Iterator I A} (fn : core.ops.function.FnMut F A B) {i j : I} {f : F}
    (stop : it.next i = ok (none,j)) : (IteratorMap it fn).next ⟨i,f⟩ = ok (none,⟨j,f⟩) := by
  simp [core.iter.adapters.map.Map.next,stop]

private theorem ranked {i : core.slice.iter.Iter bald_args_common.Input} {xs : List bald_args_common.Input}
    (run : (IteratorSliceIter bald_args_common.Input).Yields i xs) :
    ∀ group rank : Std.U32, rank.val + 1024 * xs.length ≤ Std.U32.max →
      ∃ ys : List Std.U32, (IteratorMap (IteratorSliceIter bald_args_common.Input)
          scan_ranks.closure.Insts.CoreOpsFunctionFnMutTupleShared2InputU32).Yields ⟨i,(group,rank)⟩ ys ∧
        ys.map (·.val) = walk group rank.val (xs.map (·.group)) := by
  induction run with
  | @nil _ t stop =>
    intro group rank _
    exact ⟨[],.nil (ended _ stop),rfl⟩
  | @cons _ t x xs step _ ih =>
    intro group rank room
    rw [List.length_cons] at room
    obtain ⟨r,value,done⟩ := call group rank x (first_room room)
    obtain ⟨ys,rest,ranks⟩ := ih x.group r (by
      rw [value]
      exact next_room room _)
    refine ⟨r :: ys,.cons (mapped _ step done) rest,?_⟩
    rw [List.map_cons,ranks,List.map_cons,walk,value]

private def after (prev : Std.U32) (groups : List Std.U32) (i : Nat) : Bool :=
  decide (groups[i]? = some 0#u32 ∨ groups[i]? ≠ (prev :: groups)[i]?)

private theorem walk_count (gs : List Std.U32) : ∀ prev rank i, i < gs.length →
    (walk prev rank gs)[i]? = some (rank + 1024 * (List.range (i + 1)).countP (after prev gs)) := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    intro prev rank i h
    have first : after prev (g :: gs) 0 = decide (g = 0#u32 ∨ g ≠ prev) := by simp [after]
    have shift : after prev (g :: gs) ∘ Nat.succ = after g gs := by
      funext j
      simp [after]
    rw [List.range_succ_eq_map,List.countP_cons,List.countP_map,shift,first,walk]
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero,List.range_zero,List.countP_nil]
      by_cases c : g = 0#u32 ∨ g ≠ prev
      · simp only [c,decide_true,ite_true]
      · simp only [c,decide_false,Bool.false_eq_true,ite_false]
        rfl
    | succ i =>
      rw [List.getElem?_cons_succ,ih _ _ _ (by simpa using h)]
      by_cases c : g = 0#u32 ∨ g ≠ prev
      · simp only [c,decide_true,ite_true,Option.some.injEq]
        omega
      · simp only [c,decide_false,Bool.false_eq_true,ite_false,Nat.add_zero]

private theorem walk_length (gs : List Std.U32) : ∀ prev rank, (walk prev rank gs).length = gs.length := by
  induction gs with
  | nil => exact fun _ _ => rfl
  | cons g gs ih =>
    intro prev rank
    rw [walk,List.length_cons,ih,List.length_cons]

/-- For any inputs with room for their ranks, each input's rank is one step
past `base` for every input so far that is ungrouped or starts a group. -/
theorem scan_ranks_count (inputs : Slice bald_args_common.Input) (base : Std.U32)
    (room : base.val + 1024 * inputs.length ≤ Std.U32.max) :
    ∃ v, scan_ranks inputs base = ok v ∧ v.val.length = inputs.val.length ∧
      ∀ i (h : i < v.val.length), v.val[i].val =
        base.val + 1024 * (List.range (i + 1)).countP (starts (inputs.val.map (·.group))) := by
  have items := Iterator.Yields.ofSlice inputs 0
  rw [List.drop_zero] at items
  obtain ⟨ys,run,ranks⟩ := ranked items 0#u32 base room
  have size : ys.length = inputs.val.length := by
    have := congrArg List.length ranks
    rwa [List.length_map,walk_length,List.length_map] at this
  obtain ⟨v,done,rfl⟩ := run.collect (by rw [size]; exact inputs.property)
  refine ⟨v,?_,size,fun i h => ?_⟩
  · simp only [scan_ranks,core.slice.Slice.iter,Iterator.map.default,bind_ok]
    exact done
  have at_i := walk_count (inputs.val.map (·.group)) 0#u32 base.val i (by rw [List.length_map]; omega)
  rw [← ranks,List.getElem?_map,List.getElem?_eq_getElem h] at at_i
  refine (Option.some.inj at_i).trans ?_
  congr 2
  apply List.countP_congr
  intro j hj
  have hj : j < inputs.val.length := by
    have := List.mem_range.mp hj
    omega
  cases j with
  | zero =>
    simp only [after,starts,hj,List.getElem?_map,List.getElem?_eq_getElem,Option.map_some,Option.some.injEq,
      List.getElem?_cons_zero,true_or,decide_true,decide_eq_true_eq,iff_true]
    exact (em _).imp_right fun n h => n (Option.some.inj h)
  | succ j => simp [after,starts]

/-- The shifts that keep an input after what came before. Inputs with the
rank of the one before them, as in a group, keep its shift. -/
def Follows (s : Renumber) (rank : Std.U32) (d : Nat) : Prop :=
  s.shift.val ≤ d ∧ (s.previous ≠ some rank → s.next.val ≤ rank.val + d)

/-- From any state, an input moves by the least shift that keeps the order,
exactly when that leaves it and the next even rank in range. -/
theorem place_least (s : Renumber) (rank last : Std.U32) :
    ∃ d t, Follows s rank d ∧ (∀ e, Follows s rank e → d ≤ e) ∧
      if max rank.val last.val + d + 2 ≤ Std.U32.max then
        ∃ v, Renumber.place s rank last = ok (some v,t) ∧ v.val = d ∧ t.shift = v ∧ t.previous = some rank ∧
          t.next.val = max rank.val last.val + d + 2
      else Renumber.place s rank last = ok (none,t) := by
  have ne : core.cmp.PartialEq.ne.trait_default (core.cmp.PartialEqOption core.cmp.PartialEqU32) s.previous
      (some rank) = ok (decide (s.previous ≠ some rank)) := by
    cases h : s.previous with
    | none => simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,core.option.PartialEqOption.eq]
    | some p =>
      simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,core.option.PartialEqOption.eq]
      exact UScalar.eq_equiv ..
  have sub : (core.num.U32.saturating_sub s.next rank).val = s.next.val - rank.val := by
    simp only [core.num.U32.saturating_sub,UScalar.saturating_sub,Nat.zero_max]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le ..) s.next.hBounds)
  have big : ∀ a b : Std.U32, (core.cmp.impls.OrdU32.max a b).val = max a.val b.val := by
    intro a b
    simp only [core.cmp.impls.OrdU32.max]
    split <;> scalar_tac
  obtain ⟨d,value,follows,least,eq⟩ : ∃ d : Std.U32,
      d.val = (if s.previous ≠ some rank then max s.shift.val (s.next.val - rank.val) else s.shift.val) ∧
      Follows s rank d.val ∧ (∀ e, Follows s rank e → d.val ≤ e) ∧
      (if (decide (s.previous ≠ some rank)) = true then do
          let i1 ← lift (core.num.U32.saturating_sub s.next rank)
          let i2 ← lift (core.cmp.impls.OrdU32.max s.shift i1)
          ok (i2,some rank)
        else ok (s.shift,s.previous)) = ok (d,some rank) := by
    by_cases h : s.previous = some rank
    · exact ⟨s.shift,by simp [h],⟨Nat.le_refl _,fun n => absurd h n⟩,fun e he => he.1,by simp [h]⟩
    · refine ⟨core.cmp.impls.OrdU32.max s.shift (core.num.U32.saturating_sub s.next rank),by simp [h,big,sub],?_,?_,
        by simp [h,lift]⟩
      · rw [big,sub]
        exact ⟨by omega,fun _ => by omega⟩
      · intro e he
        have := he.1
        have := he.2 h
        rw [big,sub]
        omega
  refine ⟨d.val,?_⟩
  have first := Std.U32.checked_add_bv_spec (core.cmp.impls.OrdU32.max rank last) d
  rw [big] at first
  simp only [Renumber.place,ne,bind_ok]
  rw [eq]
  simp only [bind_ok,uncurry,lift]
  cases a : Std.U32.checked_add (core.cmp.impls.OrdU32.max rank last) d with
  | none =>
    rw [a] at first
    refine ⟨⟨d,s.next,some rank⟩,follows,least,?_⟩
    rw [ite_eq_right (by change _ < _ at first; omega)]
    simp only [core.option.Try.branch,bind_ok,core.option.FromResidual.from_residual]
  | some x =>
    rw [a] at first
    have second := Std.U32.checked_add_bv_spec x 2#u32
    cases b : Std.U32.checked_add x 2#u32 with
    | none =>
      rw [b] at second
      refine ⟨⟨d,s.next,some rank⟩,follows,least,?_⟩
      rw [ite_eq_right (by have := first.2.1; change _ < _ + 2 at second; omega)]
      simp only [core.option.Try.branch,bind_ok,b,core.option.FromResidual.from_residual]
    | some y =>
      rw [b] at second
      have e1 := first.2.1
      have e2 : y.val = x.val + 2 := second.2.1
      have e3 : x.val + 2 ≤ Std.U32.max := second.1
      refine ⟨⟨d,y,some rank⟩,follows,least,?_⟩
      rw [ite_eq_left (by omega)]
      refine ⟨d,?_,rfl,rfl,rfl,by rw [e2,e1]⟩
      simp only [core.option.Try.branch,bind_ok,b]

#print axioms scan_ranks_count
#print axioms place_least

end InputRanks
