import LinkReadyParts

/-! The range of a shard begins at the sum of the sizes of
preceding shards. Reading its kth initialized name and reading
the corresponding global array slot therefore coincide. -/
open Aeneas Aeneas.Std Result LinkObjects LinkPlan LinkResolve
namespace LinkReference.Batch
set_option maxHeartbeats 3400000

def joinedNames (ps : List NamePart) := ps.flatMap NamePart.names

theorem joined_length (ps : List NamePart) :
    (joinedNames ps).length = Keys.capacity (ps.map NamePart.shard) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [joinedNames,NamePart.names,Keys.capacity] at ih ⊢; exact ih

theorem joined_at {ps : List NamePart} {i k : Nat} {p : NamePart}
    (hit : ps[i]? = some p) (lt : k < p.shard.size) :
    (joinedNames ps)[Keys.startOf (ps.map NamePart.shard) i + k]? = some (firstName p.visits k) := by
  induction ps generalizing i with
  | nil => simp at hit
  | cons x xs ih =>
    rw [joinedNames,List.flatMap_cons,List.map_cons]
    have len : x.names.length = x.shard.size := by simp [NamePart.names]
    cases i with
    | zero =>
      simp at hit
      subst p
      have start : Keys.startOf (x.shard :: xs.map NamePart.shard) 0 = 0 := by
        simp [Keys.startOf,Keys.capacity]
      rw [start,Nat.zero_add,List.getElem?_append_left (by omega)]
      simp [NamePart.names,lt]
    | succ i =>
      rw [List.getElem?_cons_succ] at hit
      have step : Keys.startOf (x.shard :: xs.map NamePart.shard) (i+1) =
          x.shard.size + Keys.startOf (xs.map NamePart.shard) i := by simp [Keys.startOf,Keys.capacity]
      rw [step,Nat.add_assoc,List.getElem?_append_right (by omega),len,Nat.add_sub_cancel_left]
      exact ih hit

variable {d : NameData} {n : Std.Usize} {r : Request} {j : Job} {flags : InputRow → Std.U32}
    {ss : List Keys.Shard} {total : Std.U32} {bs : Keys.Bases} {t : Keys.Table}
    {fs : List PackedFile} {ps : List NamePart}

theorem NameParts.read (h : NameParts d n r j flags fs ss bs t ps)
    (dir : Directory ss d n r j total bs t) :
    readNames ps = ok (joinedNames ps) ∧ (joinedNames ps).length = total.val := by
  have valid (p : NamePart) (mem : p ∈ ps) : p.expose = ok p.names := by
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨size,built⟩ := (h.slot i p hit).2
    rw [NamePart.expose,built.read,size]; rfl
  have read : ps.mapM NamePart.expose = ok (ps.map NamePart.names) := by
    clear h
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      obtain ⟨head,tail⟩ := List.forall_mem_cons.mp valid
      rw [List.mapM_cons,head,bind_tc_ok,ih tail,bind_tc_ok]
      rfl
  exact ⟨by rw [readNames,read,bind_ok,joinedNames,List.flatMap_def],
    by rw [joined_length,h.shards,dir.alloc.count]⟩

end LinkReference.Batch
