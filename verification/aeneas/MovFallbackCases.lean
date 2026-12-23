import OutputApplyX8664

/-! An x86-64 `mov` through the GOT whose `lea` may not reach. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64 bald_output_apply_x86_64.bald_x86_got_relax
namespace MovFallbackCases

/-- A REX prefix, the tentative `lea` of a `mov` and an empty field, with a byte on each side. -/
def tentative : Slice Std.U8 := .from [0x90#u8,0x48#u8,0x8d#u8,5#u8,0#u8,0#u8,0#u8,0#u8,0xc3#u8] (by scalar_tac)

def wrote (rtype : Std.U32) (s : Std.I64) (p : Std.I64 := 0#i64) : Option (Bool × List Nat) :=
  match (got.rewrite_out_of_reach tentative 4#usize rtype .RelaxMovToLea (false,true) (s,(-4)#i64,p)).match with
  | .ok (kept,out) => some (kept,out.val.map (·.val))
  | _ => none

/-- A legacy `mov` too far from its target does not take an immediate, even if the address fits. -/
def X40 : Option (Bool × List Nat) := wrote 9#u32 0x1000#i64 0x100000000#i64

/-- A legacy `mov` that nothing reaches is a load from the GOT again. -/
def MovRestore : Option (Bool × List Nat) := wrote 9#u32 0x100000000#i64

/-- One that is in reach has its displacement. -/
def MovField : Option (Bool × List Nat) := wrote 9#u32 0x1004#i64

/-- An assembler-approved load of an absolute symbol does not take the fast path. -/
def MovFast : Option Bool :=
  match (got.needs_mov_fallback 0x1000#i64 42#u32 true).match with
  | .ok b => some b
  | _ => none

end MovFallbackCases
