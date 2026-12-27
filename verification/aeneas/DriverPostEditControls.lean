import DriverPostEdit

namespace DriverPostEdit.Controls
open Aeneas Aeneas.Std Result Aeneas.Control Control_bald_elf_finish
open bald_resolve_shard_state
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-- Each of the three slow calls can independently change the arm. -/
theorem rejects :
    guards (fun s => s == "gc" || s == "needed") =
      [some true, some false, some false, some true] ∧
    guards (fun s => s == "common" || s == "storage") =
      [some false, some true, some false, some true] ∧
    guards (fun s => s == "lld" || s == "alignment") =
      [some false, some false, some true, some true] := ⟨rfl,rfl,rfl⟩

theorem interrupted :
    ¬ Returns fn_postEdit (entryView false false) [504,505,506,507,508,520] ∧
    ¬ Returns fn_postEdit (entryView true true) [504,505,506,507,508,520] := by
  rw [traces_exact (entry_paths false false), traces_exact (entry_paths true true)]
  decide

local instance : Foreign Unit where
  type0 := Unit
  type1 := Unit
  type2 := Unit

private def shard : ShardOut (σ := Unit) :=
  ⟨[],alloc.vec.Vec.new _,false,alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,()⟩

private def one := Slice.from [shard] (by scalar_tac)

private def emptyLists : ShardLists :=
  { positional_history := alloc.vec.Vec.new _, undefined := alloc.vec.Vec.new _,
    tls_candidates := alloc.vec.Vec.new _, has_common := false }

private theorem gathered_one : ShardLists.gather one = ok emptyLists := by
  have head := (LoopRounds.item one 0 shard [] rfl).1
  have last := LoopRounds.noItem one 1 rfl
  obtain ⟨z,a,b,v⟩ := Straight.plusSize 0#usize 0#usize (by change 0 ≤ _; scalar_tac)
  have hz : z = 0#usize := UScalar.eq_of_val_eq v
  subst hz
  have lifted : lift 0#usize = ok 0#usize := rfl
  have len (T : Type) : alloc.vec.Vec.len (alloc.vec.Vec.new T) = 0#usize := by
    apply UScalar.eq_of_val_eq
    simp [alloc.vec.Vec.new, alloc.vec.Vec.len]
  have first : ShardLists.gather_loop0 ⟨one,0⟩ 0#usize 0#usize 0#usize =
      ok (0#usize,0#usize,0#usize) := by
    unfold ShardLists.gather_loop0
    rw [LoopRounds.more (y := (⟨one,1⟩,0#usize,0#usize,0#usize)) (by
      simp only [ShardLists.gather_loop0.body, head]
      simp [shard, -alloc.vec.Vec.len, len]
      simp [*])]
    apply LoopRounds.last
    simp [ShardLists.gather_loop0.body, last]
  have extend {T : Type} (c : core.clone.Clone T) :
      alloc.vec.Vec.extend_from_slice c (alloc.vec.Vec.new T)
        (alloc.vec.Vec.deref (alloc.vec.Vec.new T)) = ok (alloc.vec.Vec.new T) := by
    obtain ⟨w,run,eq⟩ := Straight.result (alloc.vec.Vec.extend_from_slice_spec c
      (alloc.vec.Vec.new T) (alloc.vec.Vec.deref (alloc.vec.Vec.new T))
      (by simp [alloc.vec.Vec.deref, alloc.vec.Vec.new])
      (by simp [alloc.vec.Vec.deref, alloc.vec.Vec.new]))
    rw [run]
    congr 1
    apply alloc.vec.Vec.ext
    simpa [alloc.vec.Vec.deref, alloc.vec.Vec.new] using eq
  have second : ShardLists.gather_loop1 ⟨one,0⟩ emptyLists = ok emptyLists := by
    unfold ShardLists.gather_loop1
    rw [LoopRounds.more (y := (⟨one,1⟩,emptyLists)) (by
      simp [ShardLists.gather_loop1.body, head, ShardLists.add, emptyLists, shard, extend])]
    apply LoopRounds.last
    simp [ShardLists.gather_loop1.body, last]
  simp [ShardLists.gather, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    first]
  exact second

theorem witness :
    let input := live false false false false false false
    Returns fn_postEdit (entryView true false) [504,505,506,507,508,520] ∧
    guards input = negatives ∧
    Returns fn_postEdit (view input (guards input)) (route false false false) ∧
    handoff id (route false false false) = some (roots ++ [localName 503]) := by
  simpa [isRel] using from_gather gathered_one (by simp [one, shard]) (id : String → String)
    .Executable false false rfl gnu_projection.1 (common := false) rfl

#print axioms rejects
#print axioms interrupted
#print axioms witness
end DriverPostEdit.Controls
