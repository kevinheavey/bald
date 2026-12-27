import IncrementalElfMove

/-! When both addresses have homes in the existing file, no new segment
room is needed. Prove success of the translated calls for any such batch
with space for the queue, and refusal when resolution fails. -/
open Aeneas Aeneas.Std Result bald_elf_replace_placed
namespace IncrementalElf.Moving

def noRooms : Slice Room := .from [] (by simp)
def noSegments : alloc.vec.Vec Room := .from [] (by simp)

variable {F : Type} {inst : Resolver F} {ctx : F}

private theorem absent (inst : Resolver F) (a : Std.U64) :
    ∃ j, core.slice.iter.IteratorSliceIter.position
      (put.closure.Insts.CoreOpsFunctionFnMutTupleShared3RoomBool inst) ⟨noRooms,0⟩ a = ok (none,j) := by
  obtain ⟨r,j,run,h⟩ := ScanOn.position (put.closure.Insts.CoreOpsFunctionFnMutTupleShared3RoomBool inst)
    a (fun _ => false) noRooms (by simp [noRooms])
  cases r with
  | none => exact ⟨j,run⟩
  | some i => simp at h

theorem refused (q : Queue) (a : Std.U64) (s : Slice Std.U8) (live : s.val ≠ [])
    (msg : String) (failed : inst.call ctx a = ok (.Err msg)) :
    put inst noRooms ctx q a s = ok (.Err msg,noRooms,q) := by
  obtain ⟨j,search⟩ := absent inst a
  simp [put,live,core.slice.Slice.iter,search,failed,core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem enqueue (q : Queue) (a : Std.U64) (s : Slice Std.U8) (live : s.val ≠ [])
    (room : q.bytes.val.length < Std.Usize.max)
    (k : Std.U64) (found : inst.call ctx a = ok (.Ok k)) :
    ∃ next, put inst noRooms ctx q a s = ok (.Ok (),noRooms,next) ∧
      next.bytes.val.length = q.bytes.val.length + 1 := by
  obtain ⟨j,search⟩ := absent inst a
  obtain ⟨v,copy,same⟩ := Straight.result (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 s (fun _ _ => rfl))
  have full : v.val = s.val := by change v.slice.val = _; rw [← same]
  have ne : alloc.vec.Vec.is_empty v = ok false := by simp [alloc.vec.Vec.is_empty,full,live]
  obtain ⟨ws,push,eq⟩ := Straight.result (alloc.vec.Vec.push_spec q.bytes (k,v) room)
  refine ⟨{ q with bytes := ws },?_,?_⟩
  · simp [put,live,core.slice.Slice.iter,search,found,core.result.Result.Insts.CoreOpsTry.branch,
      copy,bald_elf_replace_elf.Writes.put,ne,push]
  · have h : ws.val = q.bytes.val ++ [(k,v)] := eq
    simp [h]

theorem submit (calls : List Call)
    (valid : ∀ c ∈ calls, c.2.val ≠ [] ∧ ∃ k, inst.call ctx c.1 = ok (.Ok k)) :
    ∀ q : Queue, q.bytes.val.length + calls.length ≤ Std.Usize.max →
      ∃ result, PutBytes.Puts inst ctx calls ([],q) ([],result) ∧ finish noSegments result = ok result := by
  induction calls with
  | nil =>
    intro q _
    refine ⟨q,.nil,?_⟩
    unfold finish
    refine (Straight.pass (x := noSegments) rfl _).trans ?_
    unfold finish_loop
    rw [loop.eq_def]
    have done_ : finish_loop.body noSegments q = ok (.done q) := by
      unfold finish_loop.body
      exact (Straight.pass (x := (none,noSegments)) rfl _).trans rfl
    simp only [done_,bind_ok]
  | cons c cs ih =>
    intro q space
    rw [List.length_cons] at space
    obtain ⟨live,k,found⟩ := valid c List.mem_cons_self
    obtain ⟨next,run,len⟩ := enqueue q c.1 c.2 live (by omega) k found
    obtain ⟨result,rest,done⟩ := ih (fun d m => valid d (List.mem_cons_of_mem _ m)) next (by omega)
    exact ⟨result,.cons run rest,done⟩

#print axioms refused
#print axioms enqueue
#print axioms submit
end IncrementalElf.Moving
