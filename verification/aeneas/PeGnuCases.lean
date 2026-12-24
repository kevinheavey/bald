import ArgsPeGnu

/-! Header switches from cleared settings, and parser modes. -/
open Aeneas Aeneas.Std Result bald_args_pe_gnu
namespace PeGnuCases
local instance : Foreign Unit := ⟨ok 0#u32,fun _ => ok 0#u64,fun _ => ok false⟩

/-- Settings to start from. -/
instance : Inhabited bald_args_pe.PeArgs := ⟨by
  repeat' first
    | exact false | exact "" | exact none | exact alloc.vec.Vec.new _ | exact 0#u8 | exact 0#u16 | exact 0#u32 | exact 0#u64
    | constructor!⟩

/-- Whether relocations are left out, the dynamic base, and the binding choice. -/
def after (arg : Str) : Option (Bool × Option Bool × Bool) :=
  match (header_switch arg default).match with
  | .ok (true,pe) => some (pe.fixed,pe.dynamic_base,pe.header.allow_bind)
  | _ => none

def SwitchRelocations := after (toStr "--dynamicbase")
def SwitchBind := (after (toStr "--no-bind"),after (toStr "--disable-no-bind"))

def ScriptSearchMode := match (ParserDriver.script_search .Ld).match with
  | .ok .AtExplicitScript => some 1
  | .ok .BeforeParsing => some 0
  | .ok .ParsedDirectories => some 2
  | _ => none

def EmulationWidth := match (do
    let e ← Emulation.named (toStr "i386pe")
    let mode ← ParserDriver.of .GnuPe e false false
    ParserDriver.gnu_pe_i386 mode).match with
  | .ok r => some r
  | _ => none

end PeGnuCases
