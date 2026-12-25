import X86Retpoline

/-! Observations of the stubs of indirect functions. -/
open Aeneas Aeneas.Std Result bald_x86_retpoline
namespace IpltJumpCases

def stub (endbr : Bool) (at_ slot : Std.U64) : List Nat :=
  match (x86_64_iplt_jump endbr at_ slot).match with
  | .ok b => b.val.map (·.val)
  | _ => []

def IpltJumpNear := (stub false 0x1000#u64 0x3008#u64).take 8
def IpltJumpBack := (stub true 0x3000#u64 0x1000#u64).take 11

end IpltJumpCases
