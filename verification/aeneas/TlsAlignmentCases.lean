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

/-- Two sections of 16 and 64 bytes. The image has the first, and only that one is thread-local. -/
def header (characteristics : Std.U32) : bald_coff_types.SectionHeader :=
  { «name» := Array.make 8#usize [0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8], virtual_size := 0#u32, virtual_address := 0#u32, size_of_raw_data := 64#u32, pointer_to_raw_data := 0#u32,
    pointer_to_relocations := 0#u32, pointer_to_line_numbers := 0#u32, number_of_relocations := 0#u16, number_of_line_numbers := 0#u16, characteristics }
def of {α : Type} (f : Bool → α) : core.ops.function.Fn Unit Std.Usize α := ⟨⟨⟨fun _ i => ok (f (i = 0#usize))⟩,fun _ i => ok (f (i = 0#usize),())⟩,fun _ i => ok (f (i = 0#usize))⟩
def place := of fun first => ({ script_sequence := 0#u32, out := 0#u32, off := 0#u64, disposition := if first then .Retained else .Discarded, folded := false, local_only := false } : bald_pe_write_plan.Placement)
def title := of fun first => if first then (.from [46#u8,116#u8,108#u8,115#u8] (by simp; scalar_tac) : Slice Std.U8) else .from [46#u8,98#u8] (by simp; scalar_tac)
def TlsNamed : Option Nat :=
  match (placed place title (.from [header 0x00500000#u32,header 0x00700000#u32] (by simp; scalar_tac)) 2#usize () ()).match with | .ok v => some v.val | _ => none

end TlsAlignmentCases
