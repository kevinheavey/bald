import ElfIncrLoader

/-! Small loader directories: which ones parse, and what a lookup and a repair give. -/
open Aeneas Aeneas.Std Result bald_elf_incr_loader
namespace LoaderCases

abbrev Site := LoaderSite Std.U64

def le32 (v : Std.U32) : List Std.U8 := (core.num.U32.to_le_bytes v).val
def le64 (v : Std.U64) : List Std.U8 := (core.num.U64.to_le_bytes v).val

def bytes (l : List Std.U8) : Slice Std.U8 :=
  if h : l.length ≤ 200 then .from l (by scalar_tac) else .from [] (by simp)

/-- A directory of rows of section 1, with a count and some bytes after them. -/
def image (count : Std.U64) (rows : List (Std.U32 × Std.U64 × Std.U64)) (tail : List Std.U8) : Slice Std.U8 :=
  bytes ([66#u8,67#u8,69#u8,84#u8,76#u8,68#u8,82#u8,83#u8]
    ++ le64 count ++ (rows.flatMap fun r => le32 1#u32 ++ le32 r.1 ++ le64 r.2.1 ++ le64 r.2.2) ++ tail)

def parses (s : Slice Std.U8) : Nat :=
  match (View.parse s).match with
  | .ok (some _) => 1
  | .ok none => 0
  | _ => 9

/-- Two rows of one key are refused. -/
def LoaderKeys : Bool := parses (image 2#u64 [(3#u32,16#u64,0#u64),(3#u32,16#u64,0#u64)] []) == 0

/-- The eight bytes at the address end below 2^64. -/
def LoaderAddress : Bool := parses (image 1#u64 [(3#u32,0xfffffffffffffff8#u64,0#u64)] []) == 0

/-- The relocation ends below 2^64. -/
def LoaderRow : Bool := parses (image 1#u64 [(3#u32,0#u64,0xffffffffffffffe8#u64)] []) == 0

/-- Bytes after the last row are refused. -/
def LoaderTail : Bool := parses (image 1#u64 [(3#u32,16#u64,0#u64)] [0#u8]) == 0

/-- A packed site is found again without a row. -/
def LoaderPacked : Bool :=
  let site : Site := { «section» := 1#u32, ordinal := 3#u32, address := 16#u64, row := none }
  match (encode (.from [site] (by simp; scalar_tac))).match with
  | .ok (some out) => match (View.parse out.deref).match with
    | .ok (some v) => match (View.get v 1#u32 3#u32).match with
      | .ok (some s) => s.row.isNone && s.address == 16#u64
      | _ => false
    | _ => false
  | _ => false

/-- The row after the last one of a run has no offset. -/
def LoaderRun : Bool := match (capture.RelaRun.offset { start := 64#u64, count := 2#usize } 2#usize).match with
  | .ok none => true
  | _ => false

def repaired (old : Std.U64) : Nat :=
  let site : Site := { «section» := 1#u32, ordinal := 3#u32, address := 16#u64, row := some 8#u64 }
  match (repair site (bytes (le64 0#u64 ++ le64 16#u64 ++ le64 8#u64 ++ le64 5#u64)) 16#u64 old 6#u64).match with
  | .ok (some (.Write at_ _)) => at_.val
  | .ok (some .Unchanged) => 1
  | .ok none => 0
  | _ => 2

/-- The addend is the last field of the row. -/
def LoaderAddend : Bool := repaired 5#u64 == 24

/-- Another addend in the file refuses the repair. -/
def LoaderStale : Bool := repaired 4#u64 == 0

end LoaderCases
