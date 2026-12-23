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

def filled (n : Nat) (x : Std.U8) (h : n ≤ Std.Usize.max := by scalar_tac) : Slice Std.U8 := .from (List.replicate n x) (by simpa using h)
def shown (r : Result (Slice Std.U8)) (from_ n : Nat) : Option (List Nat) :=
  match r.match with
  | .ok s => some (((s.val.drop from_).take n).map (·.val))
  | _ => none

/-- Five bytes on two-byte pages, the last two of which are adjacent, in a buffer that starts at page 4. -/
def copied := shown (write.copy_stream (filled 10 0#u8) (.from [1#u8,2#u8,3#u8,4#u8,5#u8] (by simp; scalar_tac)) (.from [4#u32,6#u32,7#u32] (by simp; scalar_tac)) 4#u32 2#usize) 0 10
def CopyRun := copied
def CopyFirst := copied

/-- The front of a file of 66 pages of 64 bytes, whose directory is on two pages. Page 65 is a map for pages that the file does not have. -/
def front := write.write_front (filled 4224 0#u8) 64#u32 66#u32 100#u32 (.from [4#u32,5#u32] (by simp; scalar_tac))
def FrontList := shown front 192 8
def FrontFree := shown front 4160 2

/-- The words of the directory of two streams, of 700 bytes and of none. -/
def DirectorySizes : Option (List Nat) :=
  match (write.encode_directory (.from [700#u32,0#u32] (by simp; scalar_tac)) (.from [.from [4#u32,5#u32] (by simp; scalar_tac),alloc.vec.Vec.new _] (by simp; scalar_tac)) 20#usize).match with
  | .ok d => some ((List.range 5).map fun i => ((d.val.drop (4*i)).take 4).foldr (fun b n => b.val + 256 * n) 0)
  | _ => none

end PageCases
