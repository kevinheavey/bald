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

/-- `n` equal bytes from `k` on. -/
def write (k : Std.U64) (n : Std.Usize) : Result (Std.U64 × alloc.vec.Vec Std.U8) := do
  let v ← alloc.vec.from_elem_global core.clone.CloneU8 7#u8 n
  ok (k,v)

/-- Which of three writes to a file of ten bytes meet no other. -/
def marks (x y z : Std.U64 × Std.Usize) : Option (List Bool) := (done? (do
  let x ← write x.1 x.2
  let y ← write y.1 y.2
  let z ← write z.1 z.2
  alone (.from [x,y,z] (by simp; scalar_tac)) 10#usize)).join.map (·.val)

/-- Both of two writes that meet are marked. -/
def AloneBoth := marks (0#u64,3#usize) (8#u64,2#usize) (2#u64,1#usize)
/-- The first write reaches past the second one and meets the third. -/
def AloneReach := marks (0#u64,6#usize) (1#u64,1#usize) (4#u64,1#usize)
/-- The last write ends after the file. -/
def AloneRange := marks (0#u64,1#usize) (1#u64,1#usize) (9#u64,2#usize)
/-- Only what meets no other write is cut into pieces. -/
def PieceMarks : Option (List Nat) := (done? (do
  let x ← write 0#u64 1#usize
  let y ← write 8#u64 1#usize
  pieces (.from [x,y] (by simp; scalar_tac)) (.from [true,false] (by simp; scalar_tac)))).map fun out => out.val.map (·.1.val)

end CopyPlanCases
