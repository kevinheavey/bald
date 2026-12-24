import ElfReplaceElf

/-! Plan copies on a small image and carry them out, as an incremental link does. -/
open Aeneas Aeneas.Std Result bald_elf_replace_elf
namespace CopyPlanCases

def done? {α : Type} (r : Result α) : Option α :=
  match r.match with
  | .ok x => some x
  | _ => none

def copy (a k n : Std.U64) : ImageCopy := ⟨a,k,n⟩

/-- The bytes after two copies of an old image of four bytes. -/
def after (file : Slice Std.U8) (x y : ImageCopy) : List Nat :=
  match (do
    let p ← copies.Copies.plan (.from [x,y] (by simp; scalar_tac)) (.from [1#u8,2#u8,3#u8,4#u8] (by simp; scalar_tac)) file.len
    match p with
    | .Ok p => do
      let (_,f,_) ← copies.Copies.store p file (alloc.vec.Vec.new _)
      ok (f.val.map (·.val))
    | .Err _ => ok [] : Result (List Nat)).match with
  | .ok bytes => bytes
  | _ => []

/-- Two halves change places. -/
def CopyExchange := after (.from [1#u8,2#u8,3#u8,4#u8] (by simp; scalar_tac)) (copy 0#u64 2#u64 2#u64) (copy 2#u64 0#u64 2#u64)
/-- The new file is too short for the source. -/
def CopyTruncated := after (.from [1#u8,2#u8,3#u8] (by simp; scalar_tac)) (copy 2#u64 0#u64 2#u64) (copy 1#u64 2#u64 1#u64)
/-- A range that ends where the image does. -/
def CopyRange := ((done? (copies.within 2#u64 2#u64 4#usize)).join.map fun r => (r.start.val,r.end.val))
/-- A copy in place after another one is kept. -/
def CopyInPlace : Option Nat := (done? (do
  let w ← Writes.copy ⟨alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩ 0#u64 1#u64 2#u64
  Writes.copy w 2#u64 2#u64 1#u64)).map fun w => w.copies.val.length

end CopyPlanCases
