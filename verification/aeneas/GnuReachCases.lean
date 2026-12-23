import PeGnuReach

/-! Fields at the edges of GNU ld's reach, as refused or not. -/
open Aeneas Aeneas.Std Result bald_pe_gnu_reach
namespace GnuReachCases

def refused (f : Field) : Bool := match (overflows f).match with
  | .ok b => b
  | _ => false

/-- An absolute target one past the reach of an RVA, brought back by its addend. -/
def PE5 : Bool := refused ⟨0x8664#u16,3#u16,(-1)#i32,0x100000000#u64,true,false,0#u64,0#u64⟩

/-- An i386 displacement across the top of the address space. -/
def ReachWrap : Bool := refused ⟨0x14c#u16,20#u16,0#i32,0xfffff000#u64,false,false,0x2000#u64,0#u64⟩

/-- An undefined weak target far below the site, by a REL32_1 field. -/
def ReachWeak : Bool := refused ⟨0x8664#u16,5#u16,0#i32,0#u64,true,true,0x1000#u64,0x140000000#u64⟩

/-- Whether a REL32 at offset one of these bytes was written, and the file. -/
def written (file : Slice Std.U8) (target site : Std.U64) : Option (Bool × List Nat) :=
  match (apply_relative file ⟨1#u32,0#u32,4#u16⟩ (target,site)).match with
  | .ok (done,out) => some (done,out.val.map (·.val))
  | _ => none

def five : Slice Std.U8 := .from [7#u8,2#u8,0#u8,0#u8,0#u8] (by scalar_tac)

/-- The stored displacement includes the field's own two. -/
def PE8 : Bool := written five 0x1010#u64 0x1000#u64 == some (true,[7,14,0,0,0])

/-- A site past 32 bits is left to the full check. -/
def ReachSite : Bool := written five 0xffffffff#u64 0x100000000#u64 == some (false,[7,2,0,0,0])

end GnuReachCases
