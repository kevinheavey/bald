import BaldElfRelr.Funs

/-! The sign bit of the original schema occupies byte 15 of this
little-endian image. It must survive even when the addend is zero. -/
open Aeneas Aeneas.Std Result bald_elf_relr

def X11 : Option Nat :=
  let image : Slice Std.U8 := .from (List.replicate 16 0#u8) (by scalar_tac)
  let data : auth.Record := ⟨.Relative,4096#u64,8#u64,0#u64,0x8000000000000000#u64,8#u64⟩
  match (auth.apply image (.Data data) 24#u64 false).match with
  | .ok (.Ok true, t) => t.val[15]?.map UScalar.val
  | _ => none
