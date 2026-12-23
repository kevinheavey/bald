import GotReach

/-! x86-64 loads through the GOT: how some are classified, reached and rewritten. -/
open Aeneas Aeneas.Std Result bald_got_reach bald_got_reach.bald_x86_got_relax
namespace GotCases

def code : GotUse → Nat
  | .RelaxMovToLea => 1 | .RelaxMov32ToLea => 2 | .RelaxAluToImmediate => 3 | .RelaxAlu32ToImmediate => 4
  | .RelaxCallToDirect => 5 | .RelaxJumpToDirect => 6 | .Slot => 0

/-- Two bytes, an opcode, a ModRM byte and an empty field. -/
def window (a b op m : Std.U8) : Slice Std.U8 := .from [a,b,op,m,0#u8,0#u8,0#u8,0#u8] (by scalar_tac)

def use (rtype : Std.U32) (a b op m : Std.U8) : Nat :=
  match (classify_gotpcrel_for rtype (window a b op m) 4#u64 (-4)#i64 true false).match with
  | .ok k => code k
  | _ => 9

def reached (kind : GotUse) (rtype : Std.U32) (absolute : Bool) (address : Std.I64 × Std.I64 × Std.I64) : Nat :=
  match (gotpcrel_reach 0#i64 kind rtype false absolute address).match with
  | .ok .PcRelative => 1
  | .ok (.Immediate _) => 2
  | .ok .Slot => 0
  | _ => 9

def rewritten (kind : GotUse) (relaxation : Relaxation) (a b op m : Std.U8) : List Nat :=
  match (rewrite_immediate (window a b op m) 4#usize kind relaxation).match with
  | .ok out => (out.val.take 4).map (·.val)
  | _ => []

/-- A legacy `mov` of an absolute target must not take the immediate. -/
def X39 : Bool := reached .RelaxMovToLea 9#u32 true (0x1000#i64,(-4)#i64,0#i64) == 1

/-- The scan gives a legacy `mov` of an absolute target out of reach a slot. -/
def X41 : Bool := match (x86_in_reach .RelaxMovToLea 9#u32 false true (some 0x90000000#u64,(-4)#i64,0#i64)).match with
  | .ok b => !b
  | _ => false

/-- `movw foo@GOTPCREL(%rip), %r8w` keeps its slot. -/
def GotWord : Bool := use 9#u32 0x66#u8 0x44#u8 0x8b#u8 5#u8 == 0

/-- REX.R alone does not make a load 64-bit. -/
def GotWide : Bool := use 9#u32 0x90#u8 0x44#u8 0x8b#u8 5#u8 == 2

/-- The last distance in reach. -/
def GotEdge : Bool := reached .RelaxCallToDirect 41#u32 false (0x80000003#i64,(-4)#i64,0#i64) == 1

/-- `mov foo@GOTPCREL(%rip), %r8` names its register by REX.B after the rewrite. -/
def GotRexB : Bool := rewritten .RelaxMovToLea .Rex 0x90#u8 0x4c#u8 0x8b#u8 5#u8 == [0x90,0x49,0xc7,0xc0]

/-- `test` with an immediate is operation 0 of its group. -/
def GotGroup : Bool := rewritten .RelaxAlu32ToImmediate .None 0x90#u8 0x90#u8 0x85#u8 0xd#u8 == [0x90,0x90,0xf7,0xc1]

end GotCases
