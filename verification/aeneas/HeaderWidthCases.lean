import PeWriteValidate

/-! Observations of the stack and heap sizes that a PE header refuses. -/
open Aeneas Aeneas.Std Result bald_pe_write_validate
namespace HeaderWidthCases

def asked (machine : Std.U16) (a b c d : Std.U64) : Option (Option Nat) :=
  match (too_wide ⟨machine,512#u32,4096#u32,a,b,c,d⟩).match with
  | .ok r => some (r.map (·.2.val))
  | _ => none

/-- The least size that does not fit. -/
def WidthEdge := asked 0x14c#u16 0#u64 0#u64 4294967296#u64 0#u64
/-- Only i386 has the narrow fields. -/
def WidthMachine := (asked 0x14c#u16 0#u64 0#u64 0#u64 4294967297#u64,asked 0x8664#u16 0#u64 0#u64 0#u64 4294967297#u64)
/-- The first refused size is the commit, not the reserve. -/
def WidthField := asked 0x14c#u16 0#u64 4294967298#u64 0#u64 4294967297#u64

end HeaderWidthCases
