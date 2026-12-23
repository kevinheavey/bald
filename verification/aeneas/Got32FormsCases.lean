import ElfI386

/-! How a GOT32X instruction is rewritten, and the relocation kept for its field. -/
open Aeneas Aeneas.Std Result bald_elf_i386
namespace Got32FormsCases

def window (op m : Std.U8) : Slice Std.U8 := .from [op,m,0#u8,0#u8,0#u8,0#u8] (by simp; scalar_tac)

/-- The form of a window as a number. -/
def form (op m : Std.U8) (pic moves : Bool) : Nat :=
  match (got32_use (window op m) 2#u64 (pic,moves) 43#u32 0#i64).match with
  | .ok .Slot => 0
  | .ok .Lea => 1
  | .ok .Immediate => 2
  | .ok .Call => 3
  | .ok .Jump => 4
  | _ => 5

def offset (use : Got32Use) (suffix : Bool) : Nat :=
  match (Got32Use.retained use (43#u32,8#u64,0#i64) suffix).match with
  | .ok (_,at_,_) => at_.val
  | _ => 0

/-- A call keeps its field unless a suffix pads it. -/
def X88 : Bool := offset .Call true == 7 && offset .Call false == 8

/-- `call *foo@GOT(%ebx)` for a fixed target of position-independent code keeps its slot. -/
def Got32Fixed : Bool := form 0xff#u8 0x93#u8 true false == 0 && form 0xff#u8 0x93#u8 true true == 3

/-- `mov foo@GOT(,%eiz), %eax` has an index, so it keeps its slot. -/
def Got32Index : Bool := form 0x8b#u8 0x84#u8 false false == 0

/-- Only the displacement alone lacks a base register. -/
def Got32Base : Bool :=
  match (got32_has_base (window 0x8b#u8 0x05#u8) 2#u64).match, (got32_has_base (window 0x8b#u8 0x45#u8) 2#u64).match with
  | .ok a, .ok b => !a && b
  | _, _ => false

end Got32FormsCases
