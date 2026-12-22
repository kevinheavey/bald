import ValidateTlsSlots

/-! A stub at 0x1000 that pushes 0x2008 and jumps through 0x3000. -/
open Aeneas Aeneas.Std Result bald_validate_tls_slots
namespace ResolverStubCases

def stub : Std.Array Std.U8 16#usize := Array.make 16#usize
  [243#u8,15#u8,30#u8,250#u8,255#u8,53#u8,254#u8,15#u8,0#u8,0#u8,255#u8,37#u8,240#u8,31#u8,0#u8,0#u8]

def reads (header : Std.U64) : Option Bool :=
  match (resolver_stub stub.to_slice 4096#u64 header 12288#u64).match with
  | .ok r => some r
  | _ => none

def ResolverMap := reads 8192#u64
def ResolverEnd := reads 8192#u64

end ResolverStubCases
