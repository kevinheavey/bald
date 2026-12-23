import ArgsPeMingw

/-! `/auto-import` switches and the MinGW mode. -/
open Aeneas Aeneas.Std Result bald_args_pe_mingw
namespace PeMingwCases

/-- Settings to start from. -/
instance : Inhabited bald_args_pe.PeArgs := ⟨by
  repeat' first
    | exact false | exact "" | exact none | exact alloc.vec.Vec.new _ | exact 0#u8 | exact 0#u16 | exact 0#u32 | exact 0#u64
    | constructor!⟩

def value {α : Type} (r : Result α) : Option α := match r.match with | .ok a => some a | _ => none

def after (word : Str) : Option (Option Bool) := value do
  let (_,pe,_) ← take word default (alloc.vec.Vec.new _) true
  ok pe.auto_import

def AutoImportNo := after (toStr "/Auto-Import:NO")
def AutoImportSlot := after (toStr "/auto-import")
def ModeDefault := value do
  let pe ← bald_args_pe.PeArgs.use_lld_mingw default
  ok pe.auto_import

end PeMingwCases
