import OutputEhReloc

/-! Observations of the value of a relocated unwind field. -/
open Aeneas Aeneas.Std Result bald_output_eh_reloc
namespace FrameFieldCases

def held (r : Result (Option Std.U64)) : Option Nat := match r.match with
  | .ok (some v) => some v.val
  | _ => none

def FrameFieldRelative := held (EhReloc.Pc32.value 0x1000#u64 (-4)#i64 0x2000#u64 false)
def FrameFieldHalf := held (EhReloc.Pc16.value 0x2000#u64 0#i64 0x2010#u64 false)
def FrameFieldCarry := held (EhReloc.Abs64.value 1#u64 (-2)#i64 0#u64 false)
def FrameFieldBack := match (cie_pointer 0x118#u64 0x100#u64).match with
  | .ok (some v) => some v.val
  | _ => none

def FrameFieldPlace := match (position 0x120#u64 0x118#u64 4#usize 0xc#usize).match with
  | .ok (some v) => some v.val
  | _ => none
def FrameFieldEnd := match (position 0x122#u64 0x118#u64 4#usize 0xc#usize).match with
  | .ok (some v) => some v.val
  | _ => none
def FrameFieldAt := match (EhReloc.Pc32.store 8#usize 0x1000#u64 (-4)#i64 0x800#u64 false).match with
  | .ok (some (.Word at_ v)) => some (at_.val,v.val)
  | _ => none

end FrameFieldCases
