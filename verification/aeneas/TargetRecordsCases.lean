import IcfRefine

/-! Two functions that point at different things. -/
open Aeneas Aeneas.Std Result
open bald_icf_refine
open bald_icf_types (Target)
open bald_icf_types.target_record
namespace TargetRecordsCases

private def words : alloc.vec.Vec Std.U32 := alloc.vec.Vec.new Std.U32
private def pool : alloc.vec.Vec Target :=
  match (do let v ← alloc.vec.Vec.push (alloc.vec.Vec.new Target) (.Lsda 5#u64); alloc.vec.Vec.push v (.Lsda 6#u64)).match with
  | .ok v => v
  | _ => alloc.vec.Vec.new Target
private def context : TargetContext := ⟨words,pool⟩
private def classes : Slice Std.U32 := (Array.make 2#usize [0#u32,1#u32]).to_slice

private def value {α β} (r : Result α) (f : α → β) : Option β :=
  match r.match with
  | .ok a => some (f a)
  | _ => none

private def equal (a b : CompactTarget) : Option Bool := value (targets_equal classes a b context) id

/-- The same offset in candidates of two classes. -/
def RES4 : Option Bool := equal ⟨0#u64,8#u64⟩ ⟨16#u64,8#u64⟩
/-- Two offsets into exception tables. -/
def RES4.inline : Option Bool := equal ⟨7#u64,1#u64⟩ ⟨7#u64,2#u64⟩
/-- Two pool entries. -/
def RES4.pool : Option Bool := equal ⟨15#u64,0#u64⟩ ⟨31#u64,0#u64⟩
/-- The first word of a string in namespace 1 with an extra of -2. -/
def TargetExtra : Option Nat := value (CompactTarget.from_view (.Merge 1#u64 9#u64 18446744073709551614#u64) context) (·.head.val)

end TargetRecordsCases
