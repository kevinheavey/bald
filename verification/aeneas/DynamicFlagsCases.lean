import LayoutBuildOptions

/-! A table with one negative thread offset, for a few outputs. -/
open Aeneas Aeneas.Std Result bald_layout_build_options bald_layout_dyn_init
namespace DynamicFlagsCases

def table : bald_got_types.GotTable where
  offsets := ⟨[]⟩
  global_addr := none
  entries := .from [(.NegTpOff (.Global 0#u32),0#u64)] (by simp; scalar_tac)
  size := 8#u64
  word := 8#u64
  ppc32_base := 0#u64
  no_relaxable_addresses := false
  short_reach := false
  tlsdesc_count := 0#u32
  addends := none
  authenticated := none

def flags (shared pie lld : Bool) (arch : bald_elf_types.Arch) (modern : Std.U64) : Nat × Nat :=
  match (configure_dynamic_flags table (shared,pie,lld,arch) false false 0#u64 modern).match with
  | .ok (a,b) => (a.val,b.val)
  | _ => (0,0)

def FlagsNegative := flags true false false .X86_64 0#u64
/-- GNU ld never reports static TLS for AArch64. -/
def FlagsArm := flags true false false .Aarch64 0#u64
def FlagsPic := flags false true false .Sh4 0#u64
/-- A shared library from GNU ld keeps the bits 0x68, which an executable drops. -/
def FlagsKeep := flags true false false .X86_64 0xff#u64

end DynamicFlagsCases
