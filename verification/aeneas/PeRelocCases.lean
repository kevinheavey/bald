import PeRelocField

/-! Relocations and thunks with a fault in one of them. -/
open Aeneas Aeneas.Std Result bald_pe_reloc_field bald_pe_reloc_field.bald_pe_output_field
namespace PeRelocCases

def number : List Std.U8 → Nat
  | [] => 0
  | b :: l => b.val + 256 * number l

def four (v : Std.U32) : Slice Std.U8 := Array.to_slice (core.num.U32.to_le_bytes v)
def twelve : Slice Std.U8 := Array.to_slice (Array.repeat 12#usize 0#u8)
def none_moved : alloc.vec.Vec (Std.U64 × Std.U16) := alloc.vec.Vec.new _

/-- The new field and the types of the base relocations, or nothing for a
refusal. -/
def linked {α} (r : Result (core.result.Result α Failure × Slice Std.U8 × alloc.vec.Vec (Std.U64 × Std.U16))) :
    Option (Nat × List Nat) :=
  match r.match with
  | .ok (.Ok _,file,moves) => some (number file.val,moves.val.map (·.2.val))
  | _ => none

/-- The words that a thunk writer leaves, or nothing for a refusal. -/
def words (r : Result (core.result.Result Unit Failure × Slice Std.U8)) : Option (List Nat) :=
  match r.match with
  | .ok (.Ok _,file) => some [number (file.val.take 4),number ((file.val.drop 4).take 4),number (file.val.drop 8)]
  | _ => none

def input (machine rtype : Std.U16) (target site base : Std.U64) (absolute : Bool := false) : RelocInput :=
  ⟨absolute,machine,0#usize,rtype,target,some 0x1ffe#u64,some 2#u16,site,base⟩

/-- REL32_1 of x64, one byte before the end of its instruction. -/
def PE1 := linked (apply (four 0#u32) (input 0x8664#u16 5#u16 0x2000#u64 0x1000#u64 0#u64) none_moved)
/-- An address of exactly 4 GiB. -/
def RelocAddress := linked (apply (four 0#u32) (input 0x8664#u16 2#u16 0x1000#u64 0#u64 0xfffff000#u64) none_moved)
/-- A symbol at -16 whose addend brings it into the image. -/
def RelocNegative :=
  linked (apply (four 32#u32) (input 0x8664#u16 3#u16 0xfffffffffffffff0#u64 0#u64 0#u64 true) none_moved)
/-- The high half of a section offset whose addend carries into it. -/
def RelocHigh := linked (apply (four 0x91000800#u32) (input 0xaa64#u16 10#u16 0#u64 0#u64 0#u64) none_moved)
/-- An 8-byte load from an address that is a multiple of 4. -/
def RelocAccess := linked (apply (four 0xf9400000#u32) (input 0xaa64#u16 7#u16 0x1004#u64 0#u64 0#u64) none_moved)
/-- `b.cond` without an addend. -/
def RelocBranch := linked (apply (four 0x54000000#u32) (input 0xaa64#u16 15#u16 0x2000#u64 0x1000#u64 0#u64) none_moved)
/-- ADRP to an absolute value out of its reach. -/
def RelocConstant :=
  linked (apply (four 0x90000003#u32) (input 0xaa64#u16 4#u16 0x2345#u64 0x1000#u64 0x140000000#u64 true) none_moved)

/-- A tail call of a missing weak function. -/
def NullJump : Option Bool :=
  match (forced.null_call (four 0xe9#u32) {input 0x8664#u16 4#u16 0#u64 0#u64 0#u64 true with field := 1#usize}).match with
  | .ok b => some b
  | _ => none
/-- The RVA of a missing symbol, in an image at 4 KiB. -/
def ForcedRva : Option Nat :=
  match (forced.apply_unresolved (four 0#u32) (input 0xaa64#u16 2#u16 0#u64 0x10#u64 0x1000#u64 true)).match with
  | .ok (.Ok true,file) => some (number file.val)
  | _ => none

/-- An absolute symbol in CodeView, in an image at 4 KiB. -/
def DebugAbsolute : Option Nat :=
  match (debug.apply (four 0#u32) .Rva (input 0x8664#u16 3#u16 0x3000#u64 0#u64 0x1000#u64 true)).match with
  | .ok (.Ok _,file) => some (number file.val)
  | _ => none

/-- SECTION of i386 to a discarded target, which BFD still moves. -/
def ClearedSection := linked (discarded.clear (four 0x12345678#u32) 0#usize 0x14c#u16 10#u16 (some .Zero) false 0#u64 none_moved)
def ClearedRange := linked (discarded.clear (four 0x12345678#u32) 0#usize 0x8664#u16 2#u16 (some .Range) true 0#u64 none_moved)

/-- A byte that holds an address. The loader cannot move it. -/
def GnuByte := linked (gnu.apply (four 0#u32) (input 0x8664#u16 0xf#u16 0x10#u64 0#u64 0#u64) none_moved false)
/-- A relative byte one past its largest number. -/
def GnuReach := linked (gnu.apply (four 0#u32) (input 0x8664#u16 0x12#u16 0x84#u64 0#u64 0#u64) none_moved false)

/-- A thunk to an address on the next page. -/
def ThunkRange := words (thunk.write_arm64_range twelve 0x1000#u64 0x2014#u64)
def ThunkAbsolute := words (thunk.write_arm64_absolute twelve 0x12345678#u64)
/-- A jump over 16 bytes. -/
def ThunkJump : Option (List Nat) :=
  match (thunk.jump false 0x1000#u64 0x1010#u64).match with
  | .ok (.Ok (b,_)) => some (b.val.map (·.val))
  | _ => none
/-- The smallest distance out of reach of TBZ. -/
def BranchFar : Option Bool :=
  match (arm64.branch_offset_fits 32768#i64 16#u32).match with
  | .ok b => some b
  | _ => none

end PeRelocCases
