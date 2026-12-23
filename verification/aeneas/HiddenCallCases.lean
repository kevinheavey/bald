import ElfIncrEndbr

/-! Symbol 3 is hidden. Its PC32 reference becomes a call through the PLT. -/
open Aeneas Aeneas.Std Result bald_elf_incr_endbr
namespace HiddenCallCases

def row (kind : Std.U8) : Slice Std.U8 :=
  .from [0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,kind,0#u8,0#u8,0#u8,3#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8] (by simp; scalar_tac)

def HiddenKind : Option Bool :=
  match (transitions.hidden_call_changed ⟨alloc.vec.Vec.from [⟨3#u32,0#u64,true⟩] (by simp; scalar_tac),"",alloc.vec.Vec.new _,alloc.vec.Vec.new _,none⟩
    (row 2#u8) (row 4#u8)).match with
  | .ok r => r
  | _ => none

end HiddenCallCases
