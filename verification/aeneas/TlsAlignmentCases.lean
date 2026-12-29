import PeTlsAlignment

/-! The alignment of an object with sections of 1, 64 and 16 bytes, and the characteristics of a directory with other bits for such data. -/
open Aeneas Aeneas.Std Result bald_pe_tls_alignment
namespace TlsAlignmentCases

def sections : core.ops.function.Fn Unit Std.Usize (Option Std.U32) where
  FnMutInst := ⟨⟨fun _ i => ok (if i = 0#usize then some 0x00100000#u32 else if i = 1#usize then some 0x00700000#u32 else some 0x00500000#u32)⟩,
    fun _ i => ok (if i = 0#usize then some 0x00100000#u32 else if i = 1#usize then some 0x00700000#u32 else some 0x00500000#u32,())⟩
  call := fun _ i => ok (if i = 0#usize then some 0x00100000#u32 else if i = 1#usize then some 0x00700000#u32 else some 0x00500000#u32)

def TlsLargest : Option Nat := match (largest sections 3#usize ()).match with | .ok v => some v.val | _ => none

def TlsBits : Option Nat :=
  match (characteristics 0x00300006#u32 (.from [16#u64,64#u64] (by simp; scalar_tac))).match with | .ok v => some v.val | _ => none

end TlsAlignmentCases
