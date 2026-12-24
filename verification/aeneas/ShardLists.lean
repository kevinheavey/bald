import ResolveShardState
import LoopRounds
import Straight

/-! Bald resolves names in shards. Then it joins the lists of the shards in shard order. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_resolve_shard_state
-- The two overflow modes need different steps.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ]

private theorem bound {α β : Type} {m : Result α} {f : α → Result β} {out : β} (h : (m >>= f) = ok out) :
    ∃ x, m = ok x ∧ f x = ok out := by
  cases m <;> simp_all

private theorem same {α : Type} {x y : α} (h : ok x = ok y) : x = y := by simpa using h

private theorem extended {T : Type} {clone : core.clone.Clone T} {v w : alloc.vec.Vec T} {s : Slice T}
    (copy : ∀ x, clone.clone x = ok x) (ran : alloc.vec.Vec.extend_from_slice clone v s = ok w) : w.val = v.val ++ s.val := by
  by_cases room : v.val.length + s.val.length ≤ Usize.max
  · obtain ⟨y,ran',eq⟩ := Straight.result (alloc.vec.Vec.extend_from_slice_spec clone v s (fun x _ => copy x) room)
    rw [ran] at ran'
    cases same ran'
    exact eq
  · unfold alloc.vec.Vec.extend_from_slice at ran
    rw [dite_eq_right room] at ran
    simp at ran

/-- `after` is `before` followed by the lists of the shards. -/
structure Joined (before : ShardLists) (shards : List (ShardOut (σ := σ))) (after : ShardLists) : Prop where
  history : after.positional_history.val = before.positional_history.val ++ shards.flatMap (·.positional_history.val)
  undefined : after.undefined.val = before.undefined.val ++ shards.flatMap (·.undefined.val)
  tls : after.tls_candidates.val = before.tls_candidates.val ++ shards.flatMap (·.tls_candidates.val)
  common : after.has_common = (before.has_common || shards.any (·.saw_common))

private theorem added {before after : ShardLists} {shard : ShardOut (σ := σ)} (ran : before.add shard = ok after) :
    Joined before [shard] after := by
  obtain ⟨h,history,ran⟩ := bound ran
  obtain ⟨u,undefined_,ran⟩ := bound ran
  obtain ⟨t,tls,ran⟩ := bound ran
  cases same ran
  exact ⟨by simpa [alloc.vec.Vec.deref] using extended (fun _ => rfl) history,by simpa [alloc.vec.Vec.deref] using extended (fun _ => rfl) undefined_,
    by simpa [alloc.vec.Vec.deref] using extended (fun _ => rfl) tls,by simp⟩

private theorem all_added (shards : Slice (ShardOut (σ := σ))) : ∀ (xs : List (ShardOut (σ := σ))) (i : Nat) (before after : ShardLists),
    shards.val.drop i = xs → ShardLists.gather_loop1 ⟨shards,i⟩ before = ok after → Joined before xs after := by
  intro xs
  induction xs with
  | nil =>
    intro i before after rest ran
    unfold ShardLists.gather_loop1 at ran
    rw [LoopRounds.last (y := before) (by simp [ShardLists.gather_loop1.body,LoopRounds.noItem shards i rest])] at ran
    cases same ran
    exact ⟨by simp,by simp,by simp,by simp⟩
  | cons x xs hyp =>
    intro i before after rest ran
    obtain ⟨next,rest',_⟩ := LoopRounds.item shards i x xs rest
    unfold ShardLists.gather_loop1 at ran
    obtain ⟨mid,step⟩ : ∃ mid, ShardLists.add before { x with marker := () } = ok mid := by
      rw [loop.eq_1] at ran
      obtain ⟨y,round,_⟩ := bound ran
      obtain ⟨n,taken,round⟩ := bound round
      rw [next] at taken
      cases same taken
      obtain ⟨mid,step,_⟩ := bound round
      exact ⟨mid,step⟩
    rw [LoopRounds.more (y := (⟨shards,i+1⟩,mid)) (by simp [ShardLists.gather_loop1.body,next,step])] at ran
    have one := added step
    have all := hyp (i+1) mid after rest' ran
    exact ⟨by simp [all.history,one.history],by simp [all.undefined,one.undefined],by simp [all.tls,one.tls],
      by simp [all.common,one.common,Bool.or_assoc]⟩

/-- Every list has the entries of all shards, in shard order, and COMMON was seen if a shard saw it. -/
theorem gathered {shards : Slice (ShardOut (σ := σ))} {lists : ShardLists} (ran : ShardLists.gather shards = ok lists) :
    lists.positional_history.val = shards.val.flatMap (·.positional_history.val) ∧
    lists.undefined.val = shards.val.flatMap (·.undefined.val) ∧
    lists.tls_candidates.val = shards.val.flatMap (·.tls_candidates.val) ∧
    lists.has_common = shards.val.any (·.saw_common) := by
  obtain ⟨it,start,ran⟩ := bound ran
  obtain ⟨⟨h,u,t⟩,_,ran⟩ := bound ran
  obtain ⟨it1,start1,ran⟩ := bound ran
  cases same start1
  have all := all_added shards shards.val 0 _ _ rfl ran
  exact ⟨by simpa [alloc.vec.Vec.with_capacity] using all.history,by simpa [alloc.vec.Vec.with_capacity] using all.undefined,by simpa [alloc.vec.Vec.with_capacity] using all.tls,by simpa using all.common⟩

#print axioms gathered

/-! ## Names that nothing defines -/

/-- The numbers of the globals that nothing defines, if the first global has number `start`. -/
def candidates (start : Nat) (gs : List (bald_resolve_types.Global (σ := σ))) : List Nat :=
  ((gs.zipIdx start).filter (·.1.rank = 0#u8)).map (·.2)

private theorem pushed {α : Type} {v w : alloc.vec.Vec α} {x : α} (h : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  by_cases room : (decide (v.val.length + 1 ≤ U32.max) || decide (v.val.length + 1 ≤ Usize.max)) = true
  · rw [dite_eq_left room] at h
    rw [← same h]; simp
  · rw [dite_eq_right room] at h
    simp at h

private abbrev values (ids : alloc.vec.Vec bald_input_types.GlobalId) := ids.val.map fun c => (show Std.U32 from c).val

private theorem undefined_loop {base : Std.U32} {gs : Slice (bald_resolve_types.Global (σ := σ))}
    (few : base.val + gs.val.length < 2^32) : ∀ (xs : List (bald_resolve_types.Global (σ := σ))) (i : Nat) (count : Std.Usize)
    (v out : alloc.vec.Vec bald_input_types.GlobalId), gs.val.drop i = xs → count.val = i → i + xs.length = gs.val.length →
    undefined_globals_loop ⟨⟨gs,i⟩,count⟩ base v = ok out → values out = values v ++ candidates (base.val + i) xs := by
  intro xs
  induction xs with
  | nil =>
    intro i count v out rest counted size ran
    obtain ⟨⟨o,it⟩,next,here⟩ := Straight.result (core.iter.adapters.enumerate.IteratorEnumerate.next_none_spec
      (core.iter.traits.iterator.IteratorSliceIter _) ⟨⟨gs,i⟩,count⟩ ⟨gs,i⟩ (by
        simp [LoopRounds.noItem gs i rest]))
    obtain ⟨rfl,-,-⟩ := here
    rw [undefined_globals_loop,LoopRounds.last (y := v) (by simp [undefined_globals_loop.body,next])] at ran
    rw [← same ran]; simp [candidates]
  | cons x xs hyp =>
    intro i count v out rest counted size ran
    obtain ⟨step,rest',_⟩ := LoopRounds.item gs i x xs rest
    simp only [List.length_cons] at size
    obtain ⟨⟨o,⟨it,count'⟩⟩,next,here⟩ := Straight.result (core.iter.adapters.enumerate.IteratorEnumerate.next_some_spec
      (core.iter.traits.iterator.IteratorSliceIter _) ⟨⟨gs,i⟩,count⟩ x ⟨gs,i+1⟩ (by
        simp [step]) (by have := gs.property; simp only; omega))
    obtain ⟨rfl,rfl,grown⟩ := here
    change count'.val = count.val + 1 at grown
    rw [undefined_globals_loop,loop.eq_1] at ran
    simp only [undefined_globals_loop.body,next,bind_ok,uncurry] at ran
    have split_ : candidates (base.val + i) (x :: xs) =
        (if x.rank = 0#u8 then [base.val + i] else []) ++ candidates (base.val + (i+1)) xs := by
      by_cases r : x.rank = 0#u8 <;> simp [candidates,r,Nat.add_assoc]
    have go := fun w => hyp (i+1) count' w out rest' (by omega) (by omega)
    obtain ⟨r,body,ran⟩ := bound ran
    simp only [bald_resolve_types.RANK_UNDEF] at body
    by_cases zero : x.rank = 0#u8
    · rw [ite_eq_left zero] at body
      obtain ⟨j,cast_,body⟩ := bound body
      obtain ⟨n,add,body⟩ := bound body
      obtain ⟨g,made,body⟩ := bound body
      obtain ⟨w,push,body⟩ := bound body
      rw [← same body] at ran
      have wide : j.val = i := by
        simp only [lift] at cast_
        rw [← same cast_,UScalar.cast_val_eq,counted]
        exact Nat.mod_eq_of_lt (by simp; omega)
      have sum : n.val = base.val + i := by
        first
        | (have eq := UScalar.add_equiv base j
           rw [add] at eq
           rw [← wide]; exact eq.2.1)
        | (simp only [lift] at add
           rw [← same add,Std.U32.wrapping_add_val_eq,wide,UScalar.size_def]
           exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega))
      have num : (show Std.U32 from g).val = base.val + i := by
        cases same made; exact sum
      rw [go w ran,split_,ite_eq_left zero,values,pushed push]
      simp [num]
    · rw [ite_eq_right zero] at body
      rw [← same body] at ran
      rw [go v ran,split_,ite_eq_right zero]; simp

/-- A shard lists exactly the numbers of its globals that nothing defines, ascending. -/
theorem undefined_exact {base : Std.U32} {gs : Slice (bald_resolve_types.Global (σ := σ))} {out : alloc.vec.Vec bald_input_types.GlobalId}
    (few : base.val + gs.val.length < 2^32) (ran : undefined_globals gs base = ok out) :
    values out = candidates base.val gs.val := by
  obtain ⟨it,start,ran⟩ := bound ran
  obtain ⟨en,counting,ran⟩ := bound ran
  cases same start
  cases same counting
  simpa [values,alloc.vec.Vec.new] using undefined_loop few gs.val 0 _ _ _ rfl rfl (by simp) ran

#print axioms undefined_exact

/-- The shards have these globals, and the first global of the first shard has number `start`. -/
inductive Placed : Nat → List (Slice (bald_resolve_types.Global (σ := σ))) → List (ShardOut (σ := σ)) → Prop
  | nil {start} : Placed start [] []
  | cons {base : Std.U32} {gs tables shard shards} : undefined_globals gs base = ok shard.undefined →
      Placed (base.val + gs.val.length) tables shards → Placed base.val (gs :: tables) (shard :: shards)

/-- The joined list has exactly the globals of the link that nothing defines, ascending. So it has no number twice. -/
theorem candidates_exact {tables : List (Slice (bald_resolve_types.Global (σ := σ)))} {shards : Slice (ShardOut (σ := σ))} {lists : ShardLists}
    (placed : Placed 0 tables shards.val) (few : (tables.flatMap (·.val)).length < 2^32) (ran : ShardLists.gather shards = ok lists) :
    values lists.undefined = candidates 0 (tables.flatMap (·.val)) ∧ (values lists.undefined).Nodup := by
  have all : ∀ {start : Nat} {tables} {xs : List (ShardOut (σ := σ))}, Placed start tables xs →
      start + (tables.flatMap (·.val)).length < 2^32 →
      (xs.flatMap (·.undefined.val)).map (fun c => (show Std.U32 from c).val) = candidates start (tables.flatMap (·.val)) := by
    intro start tables xs placed
    induction placed with
    | nil => intro _; simp [candidates]
    | cons one rest hyp =>
      intro few
      simp only [List.flatMap_cons,List.length_append] at few
      have := undefined_exact (by omega) one
      simp only [List.flatMap_cons,List.map_append,hyp (by omega)]
      rw [show List.map _ _ = _ from this]
      simp [candidates,List.zipIdx_append]
  have eq : values lists.undefined = candidates 0 (tables.flatMap (·.val)) := by
    rw [values,(gathered ran).2.1]
    exact all placed (by simpa using few)
  refine ⟨eq,eq ▸ ?_⟩
  have sub : (candidates 0 (tables.flatMap (·.val))).Sublist (((tables.flatMap (·.val)).zipIdx 0).map (·.2)) :=
    List.filter_sublist.map _
  refine sub.nodup ?_
  rw [List.zipIdx_map_snd]
  exact List.nodup_range'

#print axioms candidates_exact

end bald_resolve_shard_state
