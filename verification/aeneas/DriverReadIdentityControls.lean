import ReturnsCopies

/-! Exercise the translated sorter, including the final sentinel and a
non-COMDAT group. The order field includes every group. -/
open Aeneas Aeneas.Std Result
namespace bald_input_parse.DriverReadIdentity
open bald_input_parse_groups
open bald_input_types (ComdatGroup ComdatGroupId)

private def row (s : Std.U8) (flag : Bool) : ComdatGroup :=
  ⟨0#u64,.from [] (by simp),0#u32,s,flag⟩

private def rows : Slice ComdatGroup :=
  .from [row 15#u8 true,row 0#u8 true,row 15#u8 false,row 0#u8 true] (by simp; scalar_tac)

private def readShard (order : Slice ComdatGroupId) (offsets : Std.Array Std.U32 17#usize)
    (sh : Nat) : Option (List Nat) := do
  let lo ← offsets.val[sh]?
  let hi ← offsets.val[sh+1]?
  return ((order.val.take hi.val).drop lo.val).map (·.val)

theorem interleaved {σ : Type} [Foreign σ] (storage : bald_input_storage.LinkStorage (σ := σ)) :
    ∃ order offsets, by_shard (σ := σ) storage rows = ok (order,offsets) ∧
      readShard order offsets 0 = some [1,3] ∧ readShard order offsets 1 = some [] ∧
      readShard order offsets 15 = some [0,2] ∧ readShard order offsets 15 ≠ some [2,0] := by
  have small : ∀ g ∈ rows.val, g.shard.val < 16 := by
    simp only [rows,Slice.from_val,List.mem_cons,List.not_mem_nil,or_false]
    rintro g (rfl|rfl|rfl|rfl) <;> simp [row]
  have few : rows.val.length < 2^32 := by simp [rows]
  obtain ⟨⟨order,offsets⟩,run⟩ := sort_returns (σ := σ) (storage := storage) small few
  have atShard (sh : Nat) (lt : sh < 16) :
      readShard order offsets sh = some ((List.range rows.val.length).filter fun k =>
        (rows.val[k]?).any fun g => g.shard.val == sh) := by
    obtain ⟨lo,hi,left,right,_,_,eq⟩ := sharded small few run sh lt
    rw [← eq]
    simp [readShard,left,right]
  refine ⟨order,offsets,run,?_⟩
  rw [atShard 0 (by decide),atShard 1 (by decide),atShard 15 (by decide)]
  simp only [rows,Slice.from_val]
  decide

/-- With no group sections the reader returns the static table, including
the closing boundary at 16. There is no shard numbered 16. -/
theorem empty_tables {σ : Type} [Foreign σ] [Calls σ] (o : Object (σ := σ)) (record : Bool) :
    ∃ ct, comdat_tables o (Std.Array.empty _).to_slice record = ok (.Ok ct) ∧
      ct.groups.val = [] ∧ ct.order.val = [] ∧ ct.offsets.val = List.replicate 17 0#u32 ∧
      readShard ct.order ct.offsets 15 = some [] ∧ readShard ct.order ct.offsets 16 = none := by
  simp [comdat_tables,lift,Std.Array.empty,bald_input_types.COMDAT_OFFSETS_ZERO,readShard]

#print axioms empty_tables
#print axioms interleaved
end bald_input_parse.DriverReadIdentity
