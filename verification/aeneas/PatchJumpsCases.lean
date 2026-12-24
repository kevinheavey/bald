import ElfReplaceArch

/-! A stub, a guarded forwarding jump and a PLT entry at 0x1000. -/
open Aeneas Aeneas.Std Result bald_elf_replace_arch
namespace PatchJumpsCases

def code (r : Result (core.result.Result (alloc.vec.Vec Std.U8) String)) : List Nat :=
  match r.match with
  | .ok (.Ok v) => v.val.map (·.val)
  | _ => []

def JumpStub := code (Machine.stub .X86_64 4096#u64 12288#u64)
def JumpThunk := code (Machine.thunk .X86_64 true 4096#u64 8192#u64)
def JumpEntry : Option Nat :=
  match (Machine.entry_slot .X86_64 (Array.make 16#usize [243#u8,15#u8,30#u8,250#u8,255#u8,37#u8,16#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8])
    4096#u64).match with
  | .ok s => s.map (·.val)
  | _ => none

end PatchJumpsCases
