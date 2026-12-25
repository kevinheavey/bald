import LayoutBinConstructors
import LoopRounds
import Straight

/-! The constructors of a link are collected into one list for each output section. None is missing, none is there twice, and each list
has the order of the link. `ConstructorSort` then sorts it. -/
open Aeneas Aeneas.Std Result
open bald_layout_bin_constructors
namespace ConstructorLists

abbrev Id := bald_input_types.InputSectionId
abbrev Out := bald_layout_merge_types.OutputSectionId
abbrev Entry := Id × bald_layout_bin_names.InitPriority

/-- The inputs of the output section `o`, with their priorities. -/
def mine (home : Id → Option Out) (rank : Id → Out → bald_layout_bin_names.InitPriority) (o : Out) (inputs : List Id) : List Entry :=
  (inputs.filter fun i => decide (home i = some o)).map fun i => (i,rank i o)

variable {home : Id → Option Out} {rank : Id → Out → bald_layout_bin_names.InitPriority}

private theorem mine_other {o : Out} {i : Id} (h : home i ≠ some o) (past : List Id) : mine home rank o (past ++ [i]) = mine home rank o past := by
  simp [mine,h]

private theorem mine_next {o : Out} {i : Id} (h : home i = some o) (past : List Id) :
    mine home rank o (past ++ [i]) = mine home rank o past ++ [(i,rank i o)] := by
  simp [mine,h]

variable {T0 T1 : Type} {inst0 : core.ops.function.Fn T0 Id (Option Out)} {inst1 : core.ops.function.Fn T1 (Id × Out) bald_layout_bin_names.InitPriority}
  {f0 : T0} {f1 : T1}

private theorem walk (outputs : Slice Out) (once : outputs.val.Nodup) (inputs : Slice Id) (homes : ∀ i ∈ inputs.val, inst0.call f0 i = ok (home i))
    (ranks : ∀ i ∈ inputs.val, ∀ o, home i = some o → inst1.call f1 (i,o) = ok (rank i o)) : ∀ (rest past : List Id) (k : Nat)
    (each : alloc.vec.Vec (alloc.vec.Vec Entry)), past ++ rest = inputs.val → inputs.val.drop k = rest →
    each.val.map (·.val) = outputs.val.map (mine home rank · past) →
    ∃ out, inputs_of_each_loop inst0 inst1 ⟨inputs,k⟩ outputs f0 f1 each = ok out ∧ out.val.map (·.val) = outputs.val.map (mine home rank · inputs.val) := by
  intro rest
  induction rest with
  | nil =>
    intro past k each whole start table
    refine ⟨each,?_,by rw [table,← whole,List.append_nil]⟩
    unfold inputs_of_each_loop
    refine LoopRounds.last ?_
    simp only [inputs_of_each_loop.body,LoopRounds.noItem inputs k start,bind_ok,uncurry]
  | cons i rest ih =>
    intro past k each whole start table
    obtain ⟨step,start',mem⟩ := LoopRounds.item inputs k i rest start
    have go (each' : alloc.vec.Vec (alloc.vec.Vec Entry)) (table' : each'.val.map (·.val) = outputs.val.map (mine home rank · (past ++ [i])))
        (turn : inputs_of_each_loop.body inst0 inst1 outputs f0 f1 ⟨inputs,k⟩ each = ok (.cont (⟨inputs,k+1⟩,each'))) :
        ∃ out, inputs_of_each_loop inst0 inst1 ⟨inputs,k⟩ outputs f0 f1 each = ok out ∧
          out.val.map (·.val) = outputs.val.map (mine home rank · inputs.val) := by
      obtain ⟨out,run,is⟩ := ih (past ++ [i]) (k+1) each' (by simpa using whole) start' table'
      refine ⟨out,?_,is⟩
      unfold inputs_of_each_loop at run ⊢
      exact (LoopRounds.more turn).trans run
    cases at_ : home i with
    | none =>
      refine go each ?_ ?_
      · rw [table]
        exact List.map_congr_left fun o _ => (mine_other (by rw [at_]; simp) past).symm
      · simp only [inputs_of_each_loop.body,step,bind_ok,uncurry,homes i mem,at_]
    | some o =>
      have pos := core.slice.iter.IteratorSliceIter.position_eq
        (inputs_of_each.closure.Insts.CoreOpsFunctionFnMutTupleShared2OutputSectionIdBool inst0 inst1) o (fun x => decide (x = o)) (fun x => by
          simp [inputs_of_each.closure.Insts.CoreOpsFunctionFnMutTupleShared2OutputSectionIdBool.call_mut,
            bald_layout_merge_types.OutputSectionId.Insts.CoreCmpPartialEqOutputSectionId.eq]) outputs
      split at pos
      · rename_i low
        generalize e : Std.Usize.ofNatCore _ _ = t at pos
        have tv : t.val = outputs.val.findIdx fun x => decide (x = o) := by rw [← e]; rfl
        have here : outputs.val[t.val]? = some o := by
          rw [List.getElem?_eq_getElem (by rw [tv]; exact low)]
          have := List.findIdx_getElem (w := low)
          simp only [tv]
          simpa using this
        have long : each.val.length = outputs.val.length := by simpa using congrArg List.length table
        have inside : t.val < each.val.length := by rw [long,tv]; exact low
        have there : each.val[t.val]? = some each.val[t.val] := List.getElem?_eq_getElem inside
        have holds : each.val[t.val].val = mine home rank o past := by
          have := congrArg (·[t.val]?) table
          simpa [there,here] using this
        have few : (mine home rank o past).length + 1 ≤ Std.Usize.max := by
          have a : (mine home rank o past).length ≤ past.length := by
            unfold mine; rw [List.length_map]; exact List.length_filter_le _ _
          have b := congrArg List.length whole
          have c := inputs.property
          simp only [List.length_append,List.length_cons] at b
          omega
        obtain ⟨v,push,vv⟩ := Straight.result (alloc.vec.Vec.push_spec each.val[t.val] (i,rank i o) (by rw [holds]; omega))
        have opened : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec Entry)) each t = ok (each.val[t.val],each.set t) := by
          obtain ⟨⟨x,back⟩,run,is,put⟩ := Straight.result (alloc.vec.Vec.index_mut_usize_spec each t inside)
          rw [alloc.vec.Vec.index_mut_slice_index,run]
          rw [is,put]
        refine go (each.set t v) ?_ ?_
        · apply List.ext_getElem?
          intro j
          simp only [alloc.vec.Vec.set_val_eq,List.getElem?_map,List.getElem?_set]
          have was := congrArg (·[j]?) table
          simp only [List.getElem?_map] at was
          by_cases e : t.val = j
          · subst e
            simp only [inside,↓reduceIte,here,Option.map_some,vv,holds,mine_next at_]
          · rw [ite_eq_right e,was]
            cases other : outputs.val[j]? with
            | none => rfl
            | some x =>
              have ne : home i ≠ some x := by
                rw [at_]
                rintro ⟨rfl⟩
                obtain ⟨lt,ej⟩ := List.getElem?_eq_some_iff.mp here
                obtain ⟨lj,ek⟩ := List.getElem?_eq_some_iff.mp other
                exact e ((List.Nodup.getElem_inj_iff once).mp (ej.trans ek.symm))
              simp only [Option.map_some,mine_other ne]
        · simp only [inputs_of_each_loop.body,step,bind_ok,uncurry,homes i mem,at_,core.slice.Slice.iter,pos,opened,ranks i mem o at_,push]
      · rename_i out_
        refine go each ?_ ?_
        · rw [table]
          refine List.map_congr_left fun x mx => (mine_other ?_ past).symm
          rw [at_]
          rintro ⟨rfl⟩
          exact out_ (List.findIdx_lt_length_of_exists ⟨_,mx,by simp⟩)
        · simp only [inputs_of_each_loop.body,step,bind_ok,uncurry,homes i mem,at_,core.slice.Slice.iter,pos]

/-- **Each output section gets a list of exactly its inputs**, with their priorities, in the order of the link. -/
theorem lists_exact {outputs : Slice Out} (once : outputs.val.Nodup) {inputs : Slice Id} (homes : ∀ i ∈ inputs.val, inst0.call f0 i = ok (home i))
    (ranks : ∀ i ∈ inputs.val, ∀ o, home i = some o → inst1.call f1 (i,o) = ok (rank i o)) :
    ∃ out, inputs_of_each inst0 inst1 outputs inputs f0 f1 = ok out ∧ out.val.map (·.val) = outputs.val.map (mine home rank · inputs.val) := by
  obtain ⟨each,run,all,_⟩ := Straight.result (alloc.vec.from_elem_global_spec (core.clone.CloneallocvecVec (core.clone.CloneTuple2
    bald_input_types.InputSectionId.Insts.CoreCloneClone bald_layout_bin_names.InitPriority.Insts.CoreCloneClone)) (alloc.vec.Vec.new Entry)
    (Slice.len outputs) (by
      obtain ⟨s,copy,same⟩ := Straight.result (Slice.clone_spec (s := (alloc.vec.Vec.new Entry).slice)
        (clone := (core.clone.CloneTuple2 bald_input_types.InputSectionId.Insts.CoreCloneClone bald_layout_bin_names.InitPriority.Insts.CoreCloneClone).clone)
        fun x _ => by
          show core.clone.CloneTuple2.clone _ _ _ = _
          simp [core.clone.CloneTuple2.clone,bald_input_types.InputSectionId.Insts.CoreCloneClone.clone,
            bald_layout_bin_names.InitPriority.Insts.CoreCloneClone.clone])
      subst same
      show alloc.vec.CloneVec.clone _ _ = _
      unfold alloc.vec.CloneVec.clone
      rw [copy]; simp))
  obtain ⟨out,go,is⟩ := walk (home := home) (rank := rank) (inst0 := inst0) (inst1 := inst1) (f0 := f0) (f1 := f1) outputs once inputs homes ranks
    inputs.val [] 0 each rfl rfl (by rw [all]; simp [mine])
  refine ⟨out,?_,is⟩
  unfold inputs_of_each
  simp only [run,bind_ok,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  exact go

#print axioms lists_exact
end ConstructorLists
