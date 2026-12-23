import Aarch64GotRelax

/-! `adrp x3,_; ldr x3,[x3]` with its two GOT relocations, seen from either half. -/
open Aeneas Aeneas.Std Result bald_aarch64_got_relax
namespace GotPairsCases

def code : Slice Std.U8 := .from [0x03#u8,0x00#u8,0x00#u8,0x90#u8,0x63#u8,0x00#u8,0x40#u8,0xf9#u8] (by simp; scalar_tac)
/-- The same pair in register 31. -/
def zero : Slice Std.U8 := .from [0x1f#u8,0x00#u8,0x00#u8,0x90#u8,0xff#u8,0x03#u8,0x40#u8,0xf9#u8] (by simp; scalar_tac)

def rows : bald_reloc_records.Relocations :=
  .Full (.from [{ r_offset := 0#u64, r_info := 0x100000137#u64, r_addend := 0#i64 },
    { r_offset := 4#u64, r_info := 0x100000138#u64, r_addend := 0#i64 }] (by simp; scalar_tac))

def pair (code : Slice Std.U8) (index : Std.Usize) : Option (Option (Bool × Nat)) :=
  match (adr_pair true rows index code).match with
  | .ok o => some (o.map fun p => (p.first,p.register.val))
  | _ => none

/-- The second half finds the pair. -/
def AdrSecond := pair code 1#usize

/-- `xzr` holds no address. -/
def AdrZero := pair zero 0#usize

/-- A local symbol in section 1 is near, an undefined one is not. -/
def AdrLocal := [1#u16,0#u16].map fun s =>
  match (relaxed rows 0#usize code { st_name := 0#u32, st_info := 0#u8, st_other := 0#u8, st_shndx := s, st_value := 0#u64, st_size := 0#u64 } none true).match with
  | .ok b => some b
  | _ => none

/-- `add x3,x3,0x234`. -/
def AdrAdd := match (add_replacing { first := false, register := 3#u8 } 0x1234#u64).match with
  | .ok v => some v.val
  | _ => none

end GotPairsCases
