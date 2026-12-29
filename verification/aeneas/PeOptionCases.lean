import ArgsPeHeader

/-! What lld-link's options about the headers store. -/
open Aeneas Aeneas.Std Result bald_args_pe_header
namespace PeOptionCases

/-- Settings to start from. -/
instance : Inhabited bald_args_pe.PeArgs := ⟨by
  repeat' first
    | exact false | exact "" | exact none | exact alloc.vec.Vec.new _ | exact 0#u8 | exact 0#u16 | exact 0#u32 | exact 0#u64
    | constructor!⟩

def value {α : Type} (r : Result α) : Option α := match r.match with | .ok a => some a | _ => none

def run (key : Str) (word : Option Str) : Result (bald_args_pe.PeArgs × Option Std.U64) := do
  let (_,pe,base,_) ← option (toStr "/x",key,word) default none ⟨none,none⟩
  ok (pe,base)

def MachineName := value do let (pe,_) ← run (toStr "machine") (some (toStr "X86")); ok (pe.machine.map (·.val))
def StackField := value do let (pe,_) ← run (toStr "stack") (some (toStr "0x20")); ok (pe.header.stack_reserve.val,pe.header.stack_commit.val)
def AlignField := value do let (pe,_) ← run (toStr "align") (some (toStr "8192")); ok (pe.header.section_alignment.val,pe.header.file_alignment.val)
def SwitchAware := value do
  let (_,pe) ← choice (toStr "/x",toStr "allowbind",some (toStr "NO")) default
  let (_,pe) ← choice (toStr "/x",toStr "tsaware",none) pe
  ok (pe.header.allow_bind,pe.terminal_server_aware)

end PeOptionCases
