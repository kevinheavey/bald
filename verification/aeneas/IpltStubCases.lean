import ValidateStartup

/-! One plain stub and one that starts with `endbr64`. The last has a
stray byte before its padding. -/
open Aeneas Aeneas.Std Result bald_validate_startup
namespace IpltStubCases

def plain : Std.Array Std.U8 16#usize := Array.make 16#usize
  [255#u8,37#u8,16#u8,0#u8,0#u8,0#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8]

def marked : Std.Array Std.U8 16#usize := Array.make 16#usize
  [243#u8,15#u8,30#u8,250#u8,255#u8,37#u8,16#u8,0#u8,0#u8,0#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8]

def loose : Std.Array Std.U8 16#usize := Array.make 16#usize
  [255#u8,37#u8,16#u8,0#u8,0#u8,0#u8,0#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8]

def reads (stub : Std.Array Std.U8 16#usize) (slot : Std.U64) (ibt : Bool) : Option Bool :=
  match (ifunc.stub_targets stub 4096#u64 slot ibt).match with
  | .ok r => some r
  | _ => none

def IpltNext := reads plain 4118#u64 false
def IpltMarker := reads marked 4122#u64 true
def IpltPadding := reads loose 4118#u64 false

end IpltStubCases
