import PdbMsfWrite

/-! What the PDB writer's page functions do with a few inputs. -/
open Aeneas Aeneas.Std Result bald_pdb_msf_write
namespace PageCases

/-- The first page of a list, the last, the number of pages and the cursor after them. -/
def taken (next count : Std.U32) : Option (Option (Option Nat × Option Nat × Nat) × Nat) :=
  match (write.allocate_blocks next count ⟨⟨512#u32,by decide⟩⟩).match with
  | .ok (.Ok v,n) => some (some (v.val.head?.map (·.val),v.val.getLast?.map (·.val),v.val.length),n.val)
  | .ok (.Err _,n) => some (none,n.val)
  | _ => none

/-- From the second page before a pair of maps, by runs and one at a time. -/
def PDB1 := taken 510#u32 17#u32
def PDB1Small := taken 511#u32 3#u32

/-- The page size for a stream of `size` bytes and `n` empty ones. -/
def format (size : Std.Usize) (n : Nat) (h : n + 1 ≤ Std.Usize.max) : Option (Option Nat) :=
  match (write.select_format (.from (size :: List.replicate n 0#usize) (by simpa using h))).match with
  | .ok (.Ok b) => some (some b.val)
  | .ok (.Err _) => some none
  | _ => none

/-- The directory takes one page too many for its map. -/
def FormatDirectory := format 4288512000#usize 1600 (by scalar_tac)
/-- The free-page maps make the file too large for 4 KiB pages. -/
def FormatPairs := format 4288921600#usize 0 (by scalar_tac)
/-- This size marks an absent stream. -/
def FormatAbsent := format 4294967295#usize 0 (by scalar_tac)

/-- The places of the bytes that change in a file of `count` pages of three bytes, all of whose bits are set, and their values. -/
def maps (count : Std.Usize) (n : Nat) (h : n ≤ Std.Usize.max) : Option (List (Nat × Nat)) :=
  match (write.mark_pages_used (.from (List.replicate n 255#u8) (by simpa using h)) count 3#usize).match with
  | .ok s => some ((s.val.zipIdx.map fun (x,i) => (i,x.val)).filter (·.2 ≠ 255))
  | _ => none

def MapTail := maps 10#usize 30 (by scalar_tac)
def MapSecond := maps 8#usize 24 (by scalar_tac)
/-- The second interval of the map has the bits of pages 24 to 47. -/
def MapInterval := maps 25#usize 75 (by scalar_tac)

end PageCases
