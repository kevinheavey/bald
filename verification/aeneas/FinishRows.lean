import ShardTails
import MergeDeduped

/-! The rows of the merged inputs, from the tables that `rebase_tables` has moved. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_finish
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open _root_.bald_layout_bin_merge_dedup (small_size forall_at)
open bald_layout_merge_types (OutputSectionId OutputSection MergeFrag)
open bald_layout_bin_merge_core (MergeInputId)

variable {σ : Type} [Foreign σ] [Calls σ]

theorem none_late {d : Slice Bool} (now : ∀ x ∈ d.val, x = false) : core.slice.Slice.contains core.cmp.PartialEqBool d true = ok false := by
  unfold core.slice.Slice.contains
  generalize d.val = l at now
  induction l with
  | nil => rfl
  | cons d l ih =>
    obtain rfl := now d (List.mem_cons_self ..)
    simp only [List.anyM]
    rw [show core.cmp.impls.PartialEqBool.eq true false = ok false from rfl]
    simpa using ih fun e me => now e (List.mem_cons_of_mem _ me)

/-- Without tables that are left for later, `finish_tables` only wraps each table. -/
theorem finish_tables_gives {shards offsets : Std.Usize} (par : bald_par.Par) (storage : bald_input_storage.LinkStorage) (tables : alloc.vec.Vec (Slice MergeFrag))
    (sections : Slice MergeInputId) (late : DeferredTables offsets) (places : ShardPlaces shards)
    (now : ∀ d ∈ late.deferred.val, d = false) :
    Gives (finish_tables par storage tables sections late places) fun r => r.1.val = tables.val.map .Eager := by
  unfold finish_tables
  simp only [none_late now,bind_ok,Bool.false_eq_true,ite_false,alloc.vec.IntoIteratorVec.into_iter_borrowed]
  unfold finish_tables_loop
  refine .step fun r ran => .ret ?_
  have all : r.1.val = tables.val.map .Eager := by
    refine Gives.loops (fun x : alloc.vec.into_iter.IntoIter (Slice MergeFrag) × (alloc.vec.into_iter.IntoIter (Slice MergeFrag) → alloc.vec.into_iter.IntoIter (Slice MergeFrag)) ×
      alloc.vec.Vec FinishedTable => x.2.2.val ++ x.1.val.map .Eager = tables.val.map .Eager) (post := fun y => y.1.val = tables.val.map .Eager) ?_
      (by simp [alloc.vec.Vec.new]) r ran
    rintro ⟨it,back,made⟩ so_far
    dsimp only at so_far
    unfold finish_tables_loop.body
    dsimp only [uncurry]
    unfold alloc.vec.into_iter.IteratorIntoIter.next_borrowed alloc.vec.into_iter.IteratorIntoIter.next
    split
    · rename_i none_
      simp only [bind_ok,uncurry]
      refine .ret ?_
      rw [none_] at so_far
      simpa using so_far
    · rename_i rows rest some_
      simp only [bind_ok,uncurry]
      refine .step fun made' push => .ret ?_
      have push := pushed made' push
      dsimp only
      rw [some_] at so_far
      rw [push,← so_far]
      simp
  exact all

/-- The map of one input: its section, and the rows of its table if they are known already. -/
def MapOf {shards offsets : Std.Usize} (c : finish_merge_dedup.closure shards offsets) (i : Std.Usize) (m : bald_layout_merge_types.FragMap) : Prop :=
  ∃ o t table, c.2.1.val[i.val]? = some o ∧ c.2.2.2.1.val[i.val]? = some t ∧ c.2.2.1.val[t.val]? = some table ∧ m.1 = o ∧
    ∀ rows, table = .Eager rows → m.2.1 = some rows ∧ rows.val ≠ []

private theorem numbered {t : bald_layout_bin_merge_dedup.FragTableId} : Gives (bald_layout_bin_merge_dedup.FragTableId.index t) fun n => n.val = t.val := by
  intro n ran
  unfold bald_layout_bin_merge_dedup.FragTableId.index at ran
  rw [← returned ran]
  exact small_size t

private theorem mapped {o : OutputSectionId} {rows : Slice MergeFrag} {own : Bool} {m : bald_layout_merge_types.FragMap}
    (ran : (do massert (rows.val ≠ []); ok (o,some rows,own)) = ok m) : m = (o,some rows,own) ∧ rows.val ≠ [] := by
  obtain ⟨_,sure,ran⟩ := bound ran
  refine ⟨(returned ran).symm,?_⟩
  unfold massert at sure
  split at sure
  · assumption
  · simp at sure

theorem closure_gives {shards offsets : Std.Usize} (c : finish_merge_dedup.closure shards offsets) (i : Std.Usize) :
    Gives (finish_merge_dedup.closure.Insts.CoreOpsFunctionFnMutTupleUsizeFragMap.call_mut shards offsets c i) fun r => MapOf c i r.1 ∧ r.2 = c := by
  obtain ⟨reps,sections,tables,of_,storage,radix⟩ := c
  intro r ran
  unfold finish_merge_dedup.closure.Insts.CoreOpsFunctionFnMutTupleUsizeFragMap.call_mut at ran
  obtain ⟨rep,_,ran⟩ := bound ran
  -- The checked translation reads the section first, for its assertion.
  first
    | obtain ⟨o,o_,ran⟩ := bound ran
      obtain ⟨k,_,ran⟩ := bound ran
      obtain ⟨_,_,ran⟩ := bound ran
      obtain ⟨_,_,ran⟩ := bound ran
      obtain ⟨_,_,ran⟩ := bound ran
      obtain ⟨t,t_,ran⟩ := bound ran
      obtain ⟨n,n_,ran⟩ := bound ran
      obtain ⟨table,table_,ran⟩ := bound ran
      have o_ := got o o_
      have t_ := got t t_
      have n_ := numbered n n_
      have table_ := got table table_
      rw [n_] at table_
      cases table with
      | Eager rows =>
        dsimp only at ran
        split at ran <;>
        · obtain ⟨m,m_,ran⟩ := bound ran
          obtain ⟨is,full⟩ := mapped m_
          rw [← returned ran]
          exact ⟨⟨o,t,_,o_,t_,table_,by rw [is],fun rows' eq => by cases eq; exact ⟨by rw [is],full⟩⟩,rfl⟩
      | Lazy rows =>
        obtain ⟨m,m_,ran⟩ := bound ran
        rw [← returned ran]
        exact ⟨⟨o,t,_,o_,t_,table_,by rw [← returned m_],fun rows' no => by cases no⟩,rfl⟩
    | obtain ⟨k,_,ran⟩ := bound ran
      obtain ⟨t,t_,ran⟩ := bound ran
      obtain ⟨n,n_,ran⟩ := bound ran
      obtain ⟨table,table_,ran⟩ := bound ran
      have t_ := got t t_
      have n_ := numbered n n_
      have table_ := got table table_
      rw [n_] at table_
      cases table with
      | Eager rows =>
        dsimp only at ran
        split at ran <;>
        · obtain ⟨o,o_,ran⟩ := bound ran
          have o_ := got o o_
          obtain ⟨m,m_,ran⟩ := bound ran
          obtain ⟨is,full⟩ := mapped m_
          rw [← returned ran]
          exact ⟨⟨o,t,_,o_,t_,table_,by rw [is],fun rows' eq => by cases eq; exact ⟨by rw [is],full⟩⟩,rfl⟩
      | Lazy rows =>
        obtain ⟨o,o_,ran⟩ := bound ran
        have o_ := got o o_
        obtain ⟨m,m_,ran⟩ := bound ran
        rw [← returned ran]
        exact ⟨⟨o,t,_,o_,t_,table_,by rw [← returned m_],fun rows' no => by cases no⟩,rfl⟩

/-- One map for each input. -/
theorem from_assigned_gives {shards offsets : Std.Usize} (c : finish_merge_dedup.closure shards offsets) (inputs : alloc.vec.Vec bald_input_types.InputSectionId)
    (placements : Slice (Slice bald_layout_placement.Placement)) :
    Gives (bald_layout_placement.merge.MergeRows.from_assigned (finish_merge_dedup.closure.Insts.CoreOpsFunctionFnMutTupleUsizeFragMap shards offsets) inputs placements c)
      fun r => r.inputs = inputs ∧ r.maps.val.length = inputs.val.length ∧ ∀ (i : Nat) (m : bald_layout_merge_types.FragMap), r.maps.val[i]? = some m →
        ∃ n : Std.Usize, n.val = i ∧ MapOf c n m := by
  intro r ran
  have body : ∃ maps, core.iter.traits.iterator.Iterator.collect.default (core.iter.traits.iterator.IteratorMap (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
        (finish_merge_dedup.closure.Insts.CoreOpsFunctionFnMutTupleUsizeFragMap shards offsets)) (core.iter.traits.collect.FromIteratorVec bald_layout_merge_types.FragMap)
      ⟨{ start := 0#usize, «end» := alloc.vec.Vec.len inputs },c⟩ = ok maps ∧ r = ⟨inputs,maps⟩ := by
    unfold bald_layout_placement.merge.MergeRows.from_assigned at ran
    -- The checked translation asserts first that the placements name these inputs.
    first
      | simp only [core.iter.traits.iterator.Iterator.map.default,bind_ok] at ran
        obtain ⟨maps,made,ran⟩ := bound ran
        exact ⟨maps,made,(returned ran).symm⟩
      | obtain ⟨_,_,ran⟩ := bound ran
        obtain ⟨_,_,ran⟩ := bound ran
        obtain ⟨_,_,ran⟩ := bound ran
        obtain ⟨_,_,ran⟩ := bound ran
        simp only [core.iter.traits.iterator.Iterator.map.default,bind_ok] at ran
        obtain ⟨maps,made,ran⟩ := bound ran
        exact ⟨maps,made,(returned ran).symm⟩
  obtain ⟨maps,made,rfl⟩ := body
  simp only [core.iter.traits.iterator.Iterator.collect.default,alloc.vec.FromIteratorVec.from_iter,core.iter.traits.collect.IntoIterator.Blanket.into_iter,bind_ok] at made
  obtain ⟨l,all,made⟩ := bound made
  split at made
  · obtain rfl := returned made
    obtain ⟨xs,yields,values⟩ := Aeneas.Std.core.iter.traits.iterator.Iterator.Yields.range 0#usize (alloc.vec.Vec.len inputs)
    obtain ⟨ys,each,eq⟩ := MapRun.collected (fun {x o f'} call => (closure_gives c x (o,f') call).2) yields all
    have count : xs.length = inputs.val.length := by
      have := congrArg List.length values
      simpa using this
    refine ⟨rfl,by simp [eq,← each.length_eq,count],fun i m at_ => ?_⟩
    have at_ : ys[i]? = some m := by simpa [eq] using at_
    have lt : i < xs.length := by rw [each.length_eq]; exact (List.getElem?_eq_some_iff.mp at_).1
    obtain ⟨y,here,call⟩ := forall_at each i _ (List.getElem?_eq_getElem lt)
    rw [at_] at here
    cases here
    refine ⟨xs[i],?_,(closure_gives c _ _ call).1⟩
    have := congrArg (·[i]?) values
    simp only [List.getElem?_map,List.getElem?_eq_getElem lt,Option.map_some] at this
    rw [List.getElem?_range' (by have : (alloc.vec.Vec.len inputs).val = inputs.val.length := by simp
                                 have : (0#usize : Std.Usize).val = 0 := rfl
                                 omega)] at this
    simpa using Option.some.inj this
  · simp at made

#print axioms finish_tables_gives
#print axioms closure_gives
#print axioms from_assigned_gives
end bald_layout_bin_merge_finish
