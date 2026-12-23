import Ppc64TocSetup

/-! `addis r2,r12,0x1234; addi r2,r2,0x5678` in big-endian ELFv2, seen from either half. -/
open Aeneas Aeneas.Std Result bald_ppc64_toc_setup
namespace TocSetupCases

def code : Slice Std.U8 := .from [0x3c#u8,0x4c#u8,0x12#u8,0x34#u8,0x38#u8,0x42#u8,0x56#u8,0x78#u8] (by simp; scalar_tac)

/-- Relocations 252 and 250 against symbol 1, the second with the given addend. -/
def rows (addend : Std.I64) : bald_reloc_records.Relocations :=
  .Full (.from [{ r_offset := 2#u64, r_info := 0x1000000fc#u64, r_addend := 0#i64 },
    { r_offset := 6#u64, r_info := 0x1000000fa#u64, r_addend := addend }] (by simp; scalar_tac))

def toc : core.ops.function.Fn Unit Std.U32 Bool :=
  { FnMutInst := { FnOnceInst := { call_once := fun _ s => ok (s = 1#u32) }, call_mut := fun _ s => ok (s = 1#u32,()) },
    call := fun _ s => ok (s = 1#u32) }

/-- The bytes afterwards. -/
def after (addend : Std.I64) (index : Std.Usize) : Option (Bool × List Nat) :=
  match (absolute_pair bald_elf_ppc64.V2Be.Insts.Bald_elf_ppc64Abi toc code (rows addend) index ()).match with
  | .ok (b,out) => some (b,out.val.map UScalar.val)
  | _ => none

/-- The low half's relocation finds the pair and leaves the code alone. -/
def TocHalf := (after 4#i64 1#usize).map (·.1)

/-- The high half's relocation makes the first instruction `lis r2,0x1234`. -/
def TocLis := (after 4#i64 0#usize).map fun r => r.2.take 4

/-- The low half's addend counts from the first instruction. -/
def TocAddend := (after 0#i64 0#usize).map (·.1)

end TocSetupCases
