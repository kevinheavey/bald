import PdbMsf

/-! Reading PDB files of a few pages of 512 bytes. -/
open Aeneas Aeneas.Std Result bald_pdb_msf
namespace MsfReadCases

def slice (l : List Std.U8) : Slice Std.U8 := if h : l.length ≤ Std.Usize.max then .from l h else .from [] (by simp)

/-- A file in memory. -/
def memory : bald_file_ranges.Ranges (Slice Std.U8) where
  size s := ok (Slice.len s)
  range s k n := ok (if k.val + n.val ≤ s.val.length then some (.Borrowed (slice ((s.val.drop k.val).take n.val))) else none)
  array _ _ _ := fail .undef

def word (n : Nat) : List Std.U8 := (core.num.U32.to_le_bytes ⟨BitVec.ofNat 32 n⟩).val
def page (l : List Std.U8) : List Std.U8 := l ++ List.replicate (512 - l.length) 0#u8

/-- Seven pages: the header, two maps, the list of the directory's pages, which has page 6, two pages of a stream and the directory with these words. -/
def file (directory : List Nat) : Slice Std.U8 :=
  slice (page ((Array.to_slice bald_pdb_msf_write.write.SIGNATURE).val ++ [512,2,7,4 * directory.length,0,3].flatMap word) ++ page [] ++ page [] ++ page (word 6) ++
    List.replicate 512 17#u8 ++ page [18#u8,19#u8] ++ page (directory.flatMap word))

/-- The size and the pages of each stream, or none if the file is refused. -/
def read (directory : List Nat) : Option (Option (List (Option (Nat × List Nat)))) :=
  match (msf.streams memory (file directory)).match with
  | .ok (.Ok (_,l)) => some (some (l.val.map fun f => f.map fun (n,v) => (n.val,v.val.map (·.val))))
  | .ok (.Err _) => some none
  | _ => none

def ReadPages := read [2,514,0,4,5]
def ReadWord := read [2,514,0,4,5]
def ReadClaims := read [2,514,0,4,5]
def ReadLimit := read [1,1,7]
def ReadTail := read [1,1,4,5]

/-- The bytes from 510 on of a stream on pages 4 and 5. -/
def GatherPlace : Option (List Nat) :=
  match (msf.gather (alloc.vec.Vec.new _) (file []) 514#usize (.from [4#u32,5#u32] (by simp; scalar_tac)) 512#usize).match with
  | .ok v => some ((v.val.drop 510).map (·.val))
  | _ => none

end MsfReadCases
