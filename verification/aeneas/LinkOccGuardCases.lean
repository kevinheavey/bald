import LinkOccGuard

/-! The fast path accepts even a bogus length. Show why the indexed
spelling matters, and contrast the large-table check at the marker.
The translated next call below observes a nonzero suffix offset. -/
open Aeneas Aeneas.Std Result bald_resolve_shards
namespace LinkReference.Occurrence.Guard.Cases

private def table : Slice Std.U8 :=
  .from [0#u8,97#u8,0#u8,98#u8,99#u8,0#u8] (by simp; scalar_tac)

private def two (n : Std.U32) : Slice Meta :=
  .from [⟨1#u32,0#u32,1#u64,7#u64⟩,⟨n,0#u32,18#u64,8#u64⟩] (by simp; scalar_tac)

theorem valid : List.Forall₂ (fun (m : Meta) i => m.len.val = (BaldStage.text table i).length)
    (two 2#u32).val [1,3] := by
  simp only [two,Slice.from_val]
  exact .cons rfl (.cons rfl .nil)

theorem misaligned : ¬List.Forall₂ (fun (m : Meta) i => m.len.val = (BaldStage.text table i).length)
    (two 2#u32).val [3,1] := by
  intro h
  have no : (1 : Nat) = 2 := (List.forall₂_iff_get.mp h).2 0 (by decide) (by decide)
  contradiction

theorem fast (n : Std.U32) : advanced 5 3 table (two n) := by
  refine ⟨true,?_,(back_edge ..).mpr ⟨by decide,?_,rfl⟩⟩
  · rw [checked,ite_eq_left (by decide)]
  · simp [two]

theorem guarded : ∀ m ∈ (two 2#u32).val, m.len.val < 2^31-1 := by
  apply below (fast 2#u32)
  intro _ m mem
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨inside,rfl⟩ := List.getElem?_eq_some_iff.mp hit
  obtain ⟨size,each⟩ := List.forall₂_iff_get.mp valid
  have eq := each i inside (inside.trans_eq size)
  rw [List.get_eq_getElem] at eq
  rw [eq]
  exact text_short (by simp [table]) _

theorem count_error : ¬advanced 6 3 table (two 2#u32) := by
  intro pass
  have eq := (validated pass).2.1
  simp [two] at eq

theorem collision :
    advanced 5 3 table (two sentinel) ∧
    OccData.original_lengths_fit 0x80000000#usize (project checkRow (two sentinel)) = ok false ∧
    OccData.original_lengths_fit 0x80000000#usize (project checkRow (two 0x7ffffffe#u32)) = ok true := by
  refine ⟨fast _,?_,?_⟩ <;> rw [checked,ite_eq_right (by scalar_tac)] <;> rfl

local instance : Foreign Unit where
  type0 := Unit
  function0 _ _ _ := ok ()

private def keys : core.ops.function.Fn Unit ((Option Std.Usize) × (Std.U64 × Std.U64 × Std.Usize)) Std.U32 where
  FnMutInst := ⟨⟨fun _ _ => ok 0#u32⟩,fun s _ => ok (0#u32,s)⟩
  call _ args := ok (if args == (some 1#usize,18#u64,8#u64,2#usize) then 5#u32 else 0#u32)

private def observe (i : Std.Usize) : Option (Nat × Nat × Nat × Nat × Nat) := do
  let r : FileRows (σ := Unit) Unit := ⟨project scatterRow (two 2#u32),none,3#usize,()⟩
  let .ok (w,_) := (FileRows.Insts.Bald_resolve_namesScatterRowsOcc.next keys r i).match | none
  let .ok (.Original n c) := (bald_resolve_occ.Occ.name w.entry).match | none
  return (w.entry.sym.val,w.shard.val,w.slot.val,n.val,c.val)

#guard observe 0#usize == some (3,1,0,1,7)
#guard observe 1#usize == some (4,2,2147483653,2,8)
#guard observe 2#usize == none

#print axioms valid
#print axioms misaligned
#print axioms guarded
#print axioms count_error
#print axioms collision
end LinkReference.Occurrence.Guard.Cases
