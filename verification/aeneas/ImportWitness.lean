import ImportEntries
/-! Imports for which `assembled` says something: a program that calls one function of a library. -/
open Aeneas Aeneas.Std Result ControlFlow bald_layout_dyn_imports
namespace ImportEntries.Example

inductive World : Type
instance : Foreign World := by constructor <;> exact Unit

/-- A set of names is what it was made of. Nothing else is called. -/
instance : ForeignCalls World := ⟨ok (),fun _ _ => fail .panic,ok (.Sparse ⟨[]⟩),fun v _ => ok (.Sparse ⟨v.val⟩),fun _ _ => fail .panic,fun _ _ _ _ _ _ _ => fail .panic,fun _ _ _ _ _ _ _ => fail .panic,fun _ _ _ _ => fail .panic⟩

/-- Nothing that the tables don't use. -/
def rest : bald_resolve_types.Resolution (σ := World) := by
  repeat' first
  | exact alloc.vec.Vec.new _
  | exact none
  | exact false
  | exact 0#usize
  | exact ⟨[]⟩
  | exact ()
  | constructor!

private theorem after {α T E : Type} {m : Result α} {x : α} {f : α → Result (core.result.Result T E)} (h : m = ok x) (go : ∃ t, f x = ok (.Ok t)) : ∃ t, (m >>= f) = ok (.Ok t) :=
  ⟨go.choose,(Straight.pass h f).trans go.choose_spec⟩

/-- `assemble` for one import, in any link. -/
theorem returns (r : bald_resolve_types.Resolution (σ := World)) {v : alloc.vec.Vec (core.result.Result Outcome anyhow.Error)} (one : v.val = [.Ok (.Import true (.Plt false))]) :
    ∃ t, assemble (σ := World) (.from [] (by simp)) r none (.from [0#u32] (by simp; scalar_tac)) v = ok (.Ok t) := by
  unfold assemble
  simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.zip.trait_default,core.iter.traits.iterator.Iterator.zip.default,alloc.vec.IntoIteratorVec.into_iter,bind_ok,bald_layout_types.GlobalSet.Insts.CoreDefaultDefault.default]
  rw [show (ForeignCalls.function2 : Result bald_layout_types.GlobalSet) = ok (.Sparse ⟨[]⟩) from rfl]
  simp only [bind_ok]
  let start : ClassifiedImports := ⟨alloc.vec.Vec.new _,alloc.vec.Vec.with_capacity _ (Slice.len (.from [0#u32] (by simp; scalar_tac))),.Sparse ⟨[]⟩,alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩
  obtain ⟨t,c,run,_,_⟩ := enter (t := start) (canonical := alloc.vec.Vec.new _) (l := []) ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ 0#u32 true (.Plt false) (by simp)
  obtain ⟨take,_,_⟩ := LoopRounds.item (.from [0#u32] (by simp; scalar_tac) : Slice bald_input_types.GlobalId) 0 0#u32 [] (by simp)
  have over := LoopRounds.noItem (.from [0#u32] (by simp; scalar_tac) : Slice bald_input_types.GlobalId) 1 (by simp)
  obtain ⟨o,w,next,is⟩ : ∃ o w, alloc.vec.into_iter.IteratorIntoIter.next v = ok (o,w) ∧
      o = some (.Ok (.Import true (.Plt false))) := by
    unfold alloc.vec.into_iter.IteratorIntoIter.next
    split <;> rename_i left
    · rw [one] at left; cases left
    · rw [one] at left
      exact ⟨_,_,rfl,by rw [(List.cons.inj left).1]⟩
  subst is
  refine after (bind_tc_ok _ _) ?_
  unfold assemble_loop
  rw [LoopRounds.more (y := (⟨⟨.from [0#u32] (by simp; scalar_tac),1⟩,w⟩,none,t,c)),LoopRounds.last (y := .Ok {t with canonical_plts := .Sparse ⟨c.val⟩})]
  · exact ⟨_,rfl⟩
  · simp only [assemble_loop.body,core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,over,bind_ok,uncurry]
    exact Straight.pass (x := bald_layout_types.GlobalSet.Sparse ⟨c.val⟩) rfl _
  · simp only [assemble_loop.body,core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,take,next,bind_ok,uncurry,Bool.false_eq_true,ite_false]
    rw [show file_import _ _ _ _ _ = _ from run]
    simp only [bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]

end Example
open Example

/-- **The assumptions of `assembled` hold together.** The name gets a GOT word and an entry in the PLT, and nothing else. -/
theorem assembled_holds : ∃ t, assemble (σ := World) (.from [] (by simp)) rest none (.from [0#u32] (by simp; scalar_tac)) (.from [.Ok (.Import true (.Plt false))] (by simp; scalar_tac)) = ok (.Ok t) ∧
    t.glob_dat.val = [0#u32] ∧ t.plt_syms.val = [0#u32] ∧ t.copies.val = [] ∧ t.abs_imports.val = [] := by
  obtain ⟨t,run⟩ := returns rest (v := .from [.Ok (.Import true (.Plt false))] (by simp; scalar_tac)) (by simp)
  obtain ⟨outs,c,are,entered,_⟩ := assembled (by simp) _ run t rfl
  have outs_ : outs = [(0#u32,.Import true (.Plt false))] := by
    rcases outs with _ | ⟨⟨g,o⟩,_ | ⟨p,more⟩⟩ <;> simp at are
    obtain ⟨rfl,rfl⟩ := are
    rfl
  subst outs_
  exact ⟨t,run,entered.words,entered.calls,List.map_eq_nil_iff.1 entered.copies,entered.symbolic⟩

#print axioms assembled_holds
end ImportEntries
