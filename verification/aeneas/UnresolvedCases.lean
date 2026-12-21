import Unresolved

open Aeneas Aeneas.Std Result unresolved
namespace Wasm.UndefinedCases

inductive Status where
  | fail
  | warn
  | ignore
  | dynamic
  | bad (word : List Nat)
deriving BEq

def result (fs : List Flag) : Result (core.result.Result Policy Str) := do
  let q ← fresh
  let q ← fs.foldlM event q
  query q

def showAction (fs : List Flag) : Option Status :=
  match (result fs).match with
  | .ok (.Err s) => some (.bad (s.val.map UScalar.val))
  | .ok (.Ok p) => some (match p.action with
      | .Error => .fail
      | .Warn => .warn
      | .Ignore => .ignore
      | .ImportDynamic => .dynamic)
  | _ => none

def imports (fs : List Flag) : Option Bool :=
  match (result fs).match with
  | .ok (.Ok p) => some p.import_undefined
  | _ => none

def send (a : Action) (b : Std.Usize) (f q : Bool) : Option (Nat × Bool) :=
  let old : Report := ⟨toStr "",toStr "previous"⟩
  let xs := alloc.slice.Slice.into_vec (Array.make 2#usize [old,old]).to_slice
  match (route ⟨a,false⟩ b f q (toStr "symbol") xs).match with
  | .ok (ys,msg) => some (ys.val.length,msg.isSome)
  | _ => none

def FlagReplace := showAction [.Symbols (toStr "?"),.Symbols (toStr "report-all")]
def FlagWarn := showAction [.Warn,.Error]
def FlagHidden := showAction [.Warn,.Symbols (toStr "ignore-all"),.Symbols (toStr "report-all")]
def FlagAllow := imports [.AllowUndefined]
def FlagImport := imports [.ImportUndefined]
def FlagBad := showAction [.AllowUndefined,.Symbols (toStr "?")]
def FlagDynamic := showAction [.Symbols (toStr "import-dynamic")]
def ExportReport : Option Bool :=
  match (flags ⟨.Warn,false⟩).match with
  | .ok (b,_) => some b
  | _ => none
def ExportHard := send .Error 4#usize false true
def ExportCap := send .Error 2#usize false false
def ExportZero := send .Error 0#usize true false
def ExportQuiet := send .Warn 3#usize true true
def ExportFatal := send .Warn 2#usize true false
def ExportSink := send .Warn 3#usize false true

end Wasm.UndefinedCases
