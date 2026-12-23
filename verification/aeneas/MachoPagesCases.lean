import MachoIncrChainPages

/-! Two segments with a page each, and the page starts of small tables. -/
open Aeneas Aeneas.Std Result
open bald_macho_incr_chain_pages
namespace MachoPagesCases

/-- The table's bytes: a header, two records whose pages start at 0 and 8, imports at 88 and strings at 92. -/
def twoSegments : List Std.U8 :=
  let word (n : Std.U8) := [n,0#u8,0#u8,0#u8]
  let part (start : Std.U8) := word 24#u8 ++ [0#u8,64#u8,12#u8,0#u8] ++ List.replicate 12 0#u8 ++ [1#u8,0#u8,start,0#u8]
  word 0#u8 ++ word 32#u8 ++ word 96#u8 ++ word 100#u8 ++ List.replicate 16 0#u8 ++ word 2#u8 ++ word 16#u8 ++ word 40#u8 ++ word 0#u8 ++
    part 0#u8 ++ part 8#u8 ++ List.replicate 8 7#u8

def table : alloc.vec.Vec Std.U8 := ⟨.from twoSegments (by simp [twoSegments]; scalar_tac)⟩

/-- A byte of the table after the first segment got five pages. -/
def grown (i : Nat) : Option Nat :=
  match (grow.grow table 0#usize 5#u16 0#u64 16384#u64 true).match with
  | .ok (.Ok _,out) => out.val[i]?.map (·.val)
  | _ => none

/-- Where the second record starts. -/
def PageMoved := grown 40

/-- The start of the first new page. -/
def PageFresh := grown 72

/-- A list index that would read as a page without fixups. -/
def PageIndex : Option (Option Nat) :=
  match (grow.shifted_start 65534#u16 1#u16).match with
  | .ok r => some (r.map (·.val))
  | _ => none

/-- Whether a list whose words run past the segment's end is an error. -/
def PageEnd : Option Bool :=
  match (PageChains.Insts.CoreIterTraitsIteratorIteratorResultU16String.next
    ⟨.from [1#u8,0#u8,2#u8,128#u8] (by simp; scalar_tac),.Overflow 2#usize,3#usize⟩).match with
  | .ok (some (.Err _),_) => some true
  | .ok (some (.Ok _),_) => some false
  | _ => none

end MachoPagesCases
