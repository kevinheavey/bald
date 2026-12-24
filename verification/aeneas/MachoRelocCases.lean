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
def direct : core.ops.function.FnOnce Unit Std.U64 (core.result.Result Std.U64 Unit) where
  call_once _ t := ok (.Ok t)

def four (v : Std.U32) : Slice Std.U8 := Array.to_slice (core.num.U32.to_le_bytes v)
def eight (v : Std.U64) : Slice Std.U8 := Array.to_slice (core.num.U64.to_le_bytes v)

/-- The section afterwards, as one number, or nothing for a refusal. -/
def filled (r : Result (core.result.Result Unit (Failure Unit) × Slice Std.U8)) : Option Nat :=
  match r.match with
  | .ok (.Ok _,out) => some (number out.val)
  | _ => none

def fixup (kind : Std.U8) (width : Std.Usize := 4#usize) (addend : Std.I64 := 0#i64) (at_ : Std.Usize := 0#usize) : Fixup :=
  ⟨kind,width,at_,addend,0x1ff8#u64,0x40#u64⟩

def arm (out : Slice Std.U8) (f : Fixup) (find : Names Unit Unit) : Option Nat := filled (arm64.apply find direct out f () ())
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

end MachoRelocCases
