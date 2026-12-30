import MachoChained

/-! Chains of a small segment with a fault in one check or number. -/
open Aeneas Aeneas.Std Result bald_macho_chained
namespace MachoChainedCases

def fixup (offset target : Std.U64) : bald_macho_chain_encoding.Fixup := ⟨offset,.Rebase target,none⟩

/-- The page starts and two bytes of an image of zeros, after the chains of
pages of 16 bytes are written. -/
def run (absolute : Bool) (offset file_offset base : Std.U64) (fixups : List bald_macho_chain_encoding.Fixup)
    (short : fixups.length ≤ Std.Usize.max) (at_ : Nat × Nat) : Option (List Nat × Nat × Nat) :=
  match (pages.chain_segment absolute (Array.to_slice (Array.repeat 48#usize 0#u8)) ⟨offset,48#u64,file_offset⟩
      (.from fixups short) (alloc.vec.Vec.deref (alloc.vec.Vec.new _)) 16#u64 false base).match with
  | .ok (.Ok starts,image) => some (starts.val.map (·.val),
      ((image.val.getD at_.1 0#u8).val,(image.val.getD at_.2 0#u8).val))
  | _ => none

/-- Two pointers that share four bytes. -/
def PageOverlap := run false 0#u64 0#u64 0#u64 [fixup 0#u64 1#u64,fixup 4#u64 1#u64] (by scalar_tac) (0,4)
/-- A pointer whose last four bytes are on the next page. -/
def PageStraddle := run false 0#u64 0#u64 0#u64 [fixup 12#u64 1#u64] (by scalar_tac) (12,0)
/-- A page without pointers between two with some. -/
def PageEmpty := run false 0#u64 0#u64 0#u64 [fixup 0#u64 1#u64,fixup 32#u64 2#u64] (by scalar_tac) (0,32)
/-- A segment whose place in the file is not its place in memory. -/
def PageFile := run false 16#u64 0#u64 0#u64 [fixup 16#u64 7#u64] (by scalar_tac) (0,16)
/-- An address just below the image, where the word holds addresses. -/
def PageBase := run true 0#u64 0#u64 4096#u64 [fixup 0#u64 18446744073709551600#u64] (by scalar_tac) (0,1)

end MachoChainedCases
