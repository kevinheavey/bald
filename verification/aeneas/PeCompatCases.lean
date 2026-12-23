import ArgsPeCompat

/-! Ignored options, plugin options, forwarded words and index lists. -/
open Aeneas Aeneas.Std Result bald_args_pe_compat
namespace PeCompatCases
local instance : Foreign Unit := ⟨fun _ => ok false⟩

/-- Settings to start from. -/
instance : Inhabited bald_args_pe.PeArgs := ⟨by
  repeat' first
    | exact false | exact "" | exact none | exact alloc.vec.Vec.new _ | exact 0#u8 | exact 0#u16 | exact 0#u32 | exact 0#u64
    | constructor!⟩

def value {α : Type} (r : Result α) : Option α := match r.match with | .ok a => some a | _ => none

def IgnoredWinmd := (value (ignored (toStr "winmd") (some (toStr "No"))),value (ignored (toStr "winmd") none))
def IgnoredJoined := (value (ignored (toStr "errorreport") none),value (ignored (toStr "errorreport") (some (toStr ""))))

/-- Whether the option is dropped, or goes to the backend; an error is `none`. -/
def plugin (option : Str) : Option (Option Bool) := value do
  let r ← ignore_mingw_plugin_option option
  ok (match r with | .Ok b => some b | .Err _ => none)

def PluginEmpty := plugin (toStr "thinlto-index-only=")
def PluginValue := (plugin (toStr "dwo_dir=x"),plugin (toStr "dwo_dir"))

/-- The length of the forwarded word; zero if the option was only handled. -/
def forwarded (arg : Str) : Option (Option Nat) := value do
  let next : core.ops.function.FnMut Unit Unit (Option Str) := ⟨⟨fun _ _ => ok (some (toStr "next"))⟩,fun _ _ => ok (some (toStr "next"),())⟩
  let (r,_) ← mingw_action next arg true () default
  ok (match r with | .Ok (some (.Xlink s)) => some s.length | .Ok (some .Handled) => some 0 | _ => none)

def XlinkWord := (forwarded (toStr "-Xlink=/a:b=c"),forwarded (toStr "--Xlink"))
def XlinkJoined := forwarded (toStr "--Xlink=ab")

def IndexCleared := value do
  let tuning := (default : bald_args_pe.PeArgs).lto_tuning
  let tuning ← request_index (some [97#u8]) tuning
  let tuning ← request_index none tuning
  ok (tuning.thin_lto.map fun thin => match thin.index_only with | .List p => some (p : List Std.U8).length | _ => none)

end PeCompatCases
