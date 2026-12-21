import LinkHistoryFootprint

/-! Check a production proposal before publishing either the executable or
its cache files. Only a checked native update can install native metadata.
On any miss, sparse runtime linking uses the original command and the
last successful file, including across failed edits. -/
namespace LinkGuardRuntime
open LinkObjects LinkHistoryNative
open LinkObjects.Observed (Kind Plan)
open LinkHistoryReference (Command)

structure Proposal where
  report : LinkInputs.Report
  record : Observed.Record
  plan : Plan
  notes : List String
  cache : ByteArray
  side : ByteArray

structure Edit where
  input : Command
  proposal : Option Proposal

structure File where
  bytes : ByteArray
  metadata : Option (ByteArray × ByteArray)

abbrev State := Option File

inductive Method where
  | native (kind : Kind)
  | sparse (reason : String) (patch : LinkDelta.Patch)

structure Change where
  file : File
  method : Method

def prior (s : State) := s.map File.bytes

def candidate (s : State) (e : Edit) : ResultOf Change := do
  let some q := e.proposal | throw "no native proposal"
  let out ← propose (prior s) e.input.invocation q.report q.record q.plan q.notes q.cache q.side
  return ⟨⟨out.val.2,some (q.cache,q.side)⟩,.native out.val.1⟩

def base (s : State) : LinkDelta.State LinkPlan.Cache := ⟨prior s,[]⟩

def recovered {s : State} (why : String) (u : LinkDelta.Update (base s)) : Change :=
  ⟨⟨u.file,none⟩,.sparse why u.patch⟩

def repair (s : State) (e : Edit) : ResultOf Change :=
  match candidate s e with
  | .ok u => .ok u
  | .error why => (LinkHistoryReference.repair (base s) e.input).map (recovered why)

def advance (s : State) : ResultOf Change → State
  | .error _ => s
  | .ok u => some u.file

def run : State → List Edit → List (ResultOf Change) × State
  | s, [] => ([],s)
  | s, e :: es =>
    let out := repair s e
    let tail := run (advance s out) es
    (out :: tail.1,tail.2)

end LinkGuardRuntime
