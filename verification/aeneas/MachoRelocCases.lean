import MachoRelocField

/-! Relocations with a fault in one of them. -/
open Aeneas Aeneas.Std Result bald_macho_reloc_field
namespace MachoRelocCases

def number : List Std.U8 → Nat
  | [] => 0
  | b :: l => b.val + 256 * number l

/-- A symbol at `address`, with a stub for calls if it has one. It has a string
that starts 8 bytes further on and went to 0x9000. -/
def symbol (address : Std.U64) (stub : Option Std.U64 := none) (section_ : Option Std.U64 := none) : Names Unit Unit where
  imported _ := ok false
  import_stub _ := ok 0#u64
  import_slot _ := ok 0#u64
  weak_stub _ := ok stub
  selector_stub _ := ok none
  slot _ := ok none
  thread_slot _ := ok none
  thread_local _ := ok (.Ok ())
  address _ := ok (.Ok address)
  apart _ a := ok (if a = 8#i64 then some 0x9000#u64 else if a = 12#i64 then some 0x9004#u64 else none)
  «section» _ := ok section_
  reachable _ _ := ok (.Ok ())

/-- Calls without thunks. -/
def direct : section.Sites Unit Unit Unit where
  site _ _ := ok ((),())
  route _ _ _ t := ok (.Ok t,())

def four (v : Std.U32) : Slice Std.U8 := Array.to_slice (core.num.U32.to_le_bytes v)
def eight (v : Std.U64) : Slice Std.U8 := Array.to_slice (core.num.U64.to_le_bytes v)

/-- The section afterwards, as one number, or nothing for a refusal. -/
def filled (r : Result (core.result.Result Unit (Failure Unit) × Slice Std.U8)) : Option Nat :=
  match r.match with
  | .ok (.Ok _,out) => some (number out.val)
  | _ => none

def fixup (kind : Std.U8) (width : Std.Usize := 4#usize) (addend : Std.I64 := 0#i64) (at_ : Std.Usize := 0#usize) : Fixup :=
  ⟨kind,width,at_,addend,0x1ff8#u64,0x40#u64⟩

def arm (out : Slice Std.U8) (f : Fixup) (find : Names Unit Unit) : Option Nat := filled (do let (x,after,_) ← arm64.apply find direct out f () 0#usize (); ok (x,after))
def x64 (out : Slice Std.U8) (f : Fixup) (find : Names Unit Unit) : Option Nat := filled (x86_64.apply find out f ())
def apart (from_ from_input : Std.U64) (stored : Std.U64) (behind : Std.I128) : Option Nat :=
  filled (difference.store (symbol 0x8000#u64) (eight stored) 0#usize 8#usize ⟨0x8000#u64,from_,from_input⟩ 0#i64 behind ())

def MachoBranchWord := arm (four 0x94000000#u32) (fixup 2#u8) (symbol 0x2000#u64)
/-- Eight bytes further on is another page. -/
def MachoPageDistance := arm (four 0x90000000#u32) (fixup 3#u8) (symbol 0x2000#u64)
def MachoLoadUnits := arm (four 0xf9400000#u32) (fixup 4#u8) (symbol 0x2010#u64)
def MachoRelaxedLoad := arm (four 0xf9400021#u32) (fixup 6#u8) (symbol 0x2010#u64)
/-- An addend of four in the field and another of four before it. -/
def MachoStatedAddend := arm (eight 4#u64) (fixup 0#u8 8#usize 4#i64) (symbol 0x8000#u64)
/-- An address over 2 GiB. -/
def MachoNarrowPointer := arm (four 0#u32) (fixup 0#u8) (symbol 0x80000000#u64)
def MachoMissingSlot := arm (four 0#u32) (fixup 7#u8) (symbol 0x2000#u64)
/-- A call past the start of a function does not go to its stub. -/
def MachoStubStart := arm (four 0x94000000#u32) (fixup 2#u8 4#usize 4#i64) (symbol 0x2000#u64 (some 0x3000#u64))
def MachoSignedPointer := arm (eight 0x8000000000000010#u64) (fixup 11#u8 8#usize) (symbol 0x8000#u64)
/-- The string is reached with the 4 bytes that the assembler took off. -/
def MachoImmediate := x64 (four 4#u32) (fixup 8#u8) (symbol 0x2000#u64)
def MachoLeaOpcode :=
  x64 (Array.to_slice (Array.make 7#usize [0x48#u8,0x8b#u8,0x05#u8,0#u8,0#u8,0#u8,0#u8])) (fixup 3#u8 4#usize 0#i64 3#usize) (symbol 0x1fff#u64)
/-- A field that holds a distance in the object file. -/
def MachoFieldPlace := x64 (four 0#u32) (fixup 1#u8) (symbol 0x2000#u64 none (some 0x40#u64))
/-- The second end is a section at 0x30 in the object file. -/
def MachoSectionEnd := apart 0x7000#u64 0x30#u64 0xffffffffffffffd0#u64 0#i128
/-- The field is 4 bytes past the second end, and counts from its own place. -/
def MachoFieldBehind := apart 0x7000#u64 0#u64 8#u64 4#i128

/-! Whole sections. Symbol `n` is at `0x1000 * n`. -/

def names : Names Std.U64 Unit where
  imported _ := ok false
  import_stub _ := ok 0#u64
  import_slot _ := ok 0#u64
  weak_stub _ := ok none
  selector_stub _ := ok none
  slot _ := ok none
  thread_slot _ := ok none
  thread_local _ := ok (.Ok ())
  address a := ok (.Ok a)
  apart _ _ := ok none
  «section» _ := ok none
  reachable _ _ := ok (.Ok ())

def named (r : bald_macho_types.RelocationInfo) : Std.U64 := UScalar.ofNatCore (ty := .U64) (0x1000 * (r.r_info.val % 2^24)) (by
  have : r.r_info.val % 2^24 < 2^24 := Nat.mod_lt _ (by decide)
  change _ < 2^64; omega)

/-- Refusals end the link. The first symbol of a difference is at 0x7000. -/
def link : section.Link Unit Std.U64 Unit where
  coremarkerCopyInst := { cloneInst := { clone := fun _ => ok () } }
  check _ _ := ok (.Ok ())
  ends _ _ to_ := ok (.Ok (⟨named to_,0x7000#u64,0#u64⟩,0#i128))
  second _ to_ := ok (named to_)
  unpaired _ := ok ()
  refuse _ out _ _ _ := ok (.Err (),out)

def sites : section.Sites Unit Std.U64 Unit where
  site _ r := ok (named r,())
  route _ _ _ t := ok (.Ok t,())

def items : core.iter.traits.iterator.Iterator (List bald_macho_read.pairs.PairedRelocation) bald_macho_read.pairs.PairedRelocation where
  next l := ok (l.head?,l.tail)

/-- The section at 0x1000 with the relocations of a table. -/
def relocated (out : Slice Std.U8) (table : List bald_macho_read.pairs.PairedRelocation) (arm : Bool := true) : Option Nat :=
  match (section.apply arm names link sites items out () () table ⟨0x1000#u64,0#u64⟩).match with
  | .ok (.Ok _,after,_) => some (number after.val)
  | _ => none

/-- A BRANCH26 to symbol 2 with another addend. -/
def MachoTableAddend := relocated (four 0x94000000#u32) [⟨0#usize,⟨0#i32,0x2d000002#u32⟩,some ⟨0#usize,8#i64⟩,.Single⟩]
/-- The second of two calls. -/
def MachoTablePlace := relocated (eight 0x9400000094000000#u64)
  [⟨0#usize,⟨0#i32,0x2d000002#u32⟩,none,.Single⟩,⟨1#usize,⟨4#i32,0x2d000002#u32⟩,none,.Single⟩]
/-- A call of a place that is too far away. -/
def MachoTableRefused := relocated (four 0x94000000#u32) [⟨0#usize,⟨0#i32,0x2dffffff#u32⟩,none,.Single⟩]
/-- Symbol 9 minus symbol 7. -/
def MachoTableSecond := relocated (eight 0#u64)
  [⟨0#usize,⟨0#i32,0x1e000007#u32⟩,none,.Subtrahend (some ⟨0#i32,0x0e000009#u32⟩)⟩,⟨1#usize,⟨0#i32,0x0e000009#u32⟩,none,.Minuend⟩]
/-- The same difference in the second half of the section, which its records do not say again. -/
def MachoTableHalf := relocated (eight 0#u64)
  [⟨0#usize,⟨4#i32,0x5c000007#u32⟩,none,.Subtrahend (some ⟨4#i32,0x0c000009#u32⟩)⟩,⟨1#usize,⟨4#i32,0x0c000009#u32⟩,none,.Minuend⟩] false

end MachoRelocCases
