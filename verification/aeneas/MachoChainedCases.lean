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

def slice {α : Type} (xs : List α) : Slice α := if h : xs.length ≤ Std.Usize.max then .from xs h else .from [] (by scalar_tac)
def vec {α : Type} (xs : List α) : alloc.vec.Vec α := if h : xs.length ≤ Std.Usize.max then .from xs h else .from [] (by scalar_tac)

def bind (offset : Std.U64) (i : Std.U32) (addend : Std.I64) : bald_macho_chain_encoding.Fixup := ⟨offset,.Bind i addend,none⟩

/-- Two imports, `a` of the second library and `bc` of the first, which is optional. -/
def imports : List bald_macho_chain_encoding.Import := [⟨vec [97#u8],2#i64,false⟩,⟨vec [98#u8,99#u8],1#i64,true⟩]

/-- What an image of 48 bytes gets: nothing at 0, then two segments of 16 and 32 bytes, with pages of 16 bytes. The numbers are those of the table's
header with the format of the pointers, and the bytes from the imports on. -/
def whole (absolute : Bool) (fixups : List bald_macho_chain_encoding.Fixup) : Option (List Nat × List Nat) :=
  match (describe (Array.to_slice (Array.repeat 48#usize 0#u8)) (slice [⟨0#u64,0#u64,0#u64⟩,⟨0#u64,16#u64,0#u64⟩,⟨16#u64,32#u64,16#u64⟩]) (slice fixups) (slice imports) 16#u16 false absolute
      0#u64).match with
  | .ok (.Ok (some out),_) =>
    let word := fun p n => (List.range n).foldr (fun i rest => (out.val.getD (p+i) 0#u8).val+256*rest) 0
    some ([word 16 4,word 20 4,word (32+word (32+8) 4+6) 2],(out.val.drop (word 8 4)).map (·.val))
  | _ => none

/-- One import with two small addends needs one record. -/
def ChainedNumber := (whole false [bind 0#u64 1#u32 4#i64,bind 8#u64 1#u32 8#i64]).map (·.1)
/-- The place of the second name, after an empty one. -/
def ChainedName := (whole false [bind 0#u64 1#u32 0#i64,bind 8#u64 0#u32 0#i64]).map (·.2)
/-- An optional import. -/
def ChainedWeak := (whole false [bind 0#u64 0#u32 0#i64,bind 8#u64 1#u32 0#i64]).map (·.2)
/-- A pointer right behind a segment is in the next one. -/
def ChainedEnd : Option (List (List Nat)) :=
  match (plan.chain_segments (Array.to_slice (Array.repeat 48#usize 0#u8)) (slice [⟨0#u64,16#u64,0#u64⟩,⟨16#u64,32#u64,16#u64⟩]) (slice [(0#u64,0#usize),(16#u64,1#usize)])
      (slice [fixup 0#u64 1#u64,fixup 16#u64 1#u64]) (slice [none,none]) ⟨false,16#u64,false,0#u64⟩).match with
  | .ok (.Ok pages,_) => some (pages.val.map fun p => p.val.map (·.val))
  | _ => none
/-- A pointer behind all segments. -/
def ChainedLeft := (whole false [fixup 0#u64 1#u64,fixup 48#u64 1#u64]).map (·.1)
/-- The older format, whose targets are addresses. -/
def ChainedFormat := (whole true [fixup 0#u64 1#u64]).map (·.1)

end MachoChainedCases
