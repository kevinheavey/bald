import OutputApplyI386

/-! An i386 branch through the GOT, rewritten or kept. -/
open Aeneas Aeneas.Std Result bald_output_apply_i386
namespace Got32WriteCases

/-- A `call` or `jmp` through a slot, addressed from `%ebx`, between two bytes. -/
def window (m : Std.U8) : Slice Std.U8 := .from [0x55#u8,0xff#u8,m,0#u8,0#u8,0#u8,0#u8,0xc3#u8] (by scalar_tac)

def wrote (op : site.GotRewrite) (m : Std.U8) (suffix : Bool) : List Nat :=
  match (op.write (window m) 3#usize 0x2000#i64 (0x1000#u64,0x3000#u64) (suffix,0x67#u8)).match with
  | .ok (some _,out) => out.val.map (·.val)
  | _ => []

/-- A jump starts one byte before the old field. -/
def Got32Jump : List Nat := wrote .Jump 0xa3#u8 false

/-- So does a call that is padded after it. -/
def Got32Suffix : List Nat := wrote .Call 0x93#u8 true

/-- A branch to an address that does not move with the image keeps its slot. -/
def X89 : Option Bool :=
  match (do let f ← bald_elf_i386.got32_use (window 0x93#u8) 3#u64 (true,false) 43#u32 0#i64
            site.GotRewrite.from_use f).match with
  | .ok o => some o.isNone
  | _ => none

/-- The slot's distance from the base register. -/
def Got32Slot : Option Nat :=
  match (got32_field (window 0x93#u8) 3#usize 0x3010#i64 0x3000#i64 0#i64).match with
  | .ok v => some v.val
  | _ => none

end Got32WriteCases
