import LinkHistoryClients
import LinkHistoryDynamicIO

/-! Replay a two-directory policy one command at a time. Read a fast
publication only after replaying its stores and checking all affected
installed clients. -/
namespace LinkHistoryClients.Replay
open LinkHistoryDynamic (Invocation readInvocation)
open LinkObjects.Observed (Kind readPlan)
open System (FilePath)

structure Call where
  dst : Nat
  tag : String
  command : Invocation
  raw : List ByteArray
  route : String
  log : List String

structure Submission (α : Type) where
  recipe : Recipe α
  kind : Kind
  refusal : ByteArray → ByteArray → Except String Unit

structure Interface (α : Type) where
  policy : Policy α
  parse : Directory α → Call → Except String (Submission α)
  report : Directory α → IO Unit := fun _ => pure ()

variable {α : Type}

private def entry (dir : FilePath) (path tag route : String) (keys : List String) : IO Call := do
  let some dst := path.toNat? | throw (IO.userError "invalid destination")
  let some runtime := keys.mapM String.toNat? | throw (IO.userError "invalid dependency")
  let (command,log) ← readInvocation dir runtime true
  let count := ((← dir.readDir).toList.filter (·.fileName.startsWith "obs-unit-")).length
  let raw ← (List.range count).mapM fun n => IO.FS.readBinFile (dir / s!"obs-unit-{n}")
  return ⟨dst,tag,command,raw,route,log⟩

private def compareFiles (dir : FilePath) (t : Directory α) (dst : Nat) : IO Unit := do
  let some a := t.files.reference dst | throw (IO.userError "missing reference publication")
  let some b := t.files.native dst | throw (IO.userError "missing native publication")
  unless (← IO.FS.readBinFile (dir / "warm")).data == b.data do
    throw (IO.userError "different native publication")
  unless (← IO.FS.readBinFile (dir / "fresh")).data == a.data do
    throw (IO.userError "different fresh link")
  IO.FS.writeBinFile (dir / "repaired") a

structure Result (α : Type) where
  current : Directory α := empty
  accepted : Nat := 0
  fast : Nat := 0
  checked : Nat := 0
  refused : Nat := 0
  withheld : Nat := 0

private def command (ui : Interface α) (alone_ : Bool) (prior : Result α)
    (action : String) (dir : FilePath) (e : Call) : IO (Result α) := do
  let s := if alone_ then alone prior.current else prior.current
  let d ← IO.ofExcept (ui.parse s e)
  unless e.dst == d.recipe.dst do throw (IO.userError "different destination")
  let file ← if d.kind.warm || !d.kind.success then pure ByteArray.empty
    else IO.FS.readBinFile (dir / "warm")
  let p ← readPlan dir e.route file
  if !d.kind.success then
    unless action == "refuse" && p.isNone do throw (IO.userError "unpublished candidate")
    let before ← IO.FS.readBinFile (dir / "before")
    let after ← IO.FS.readBinFile (dir / "warm")
    IO.ofExcept (d.refusal before after)
    return {prior with current := s, refused := prior.refused+1}
  let some plan := p | throw (IO.userError "missing native plan")
  let change : Change α := ⟨d.recipe,d.kind,plan⟩
  if action == "withhold" then
    let isolated ← IO.ofExcept (candidate ui.policy true (alone s) change)
    match candidate ui.policy true s change with
    | .ok _ => throw (IO.userError "expected a broken incumbent")
    | .error why =>
      compareFiles dir isolated e.dst
      IO.println s!"Withheld replacement at {e.dst} after checking an installed consumer ({why})."
      return {prior with withheld := prior.withheld+1}
  unless action == "accept" do throw (IO.userError "unexpected client action")
  let t ← IO.ofExcept (candidate ui.policy true s change)
  compareFiles dir t e.dst
  let affected := (retained s e.dst).countP (fun r => e.dst ∈ r.keys)
  return {prior with
    current := t
    accepted := prior.accepted+1
    fast := prior.fast+d.kind.warm.toNat
    checked := prior.checked+affected}

/-- With `alone_`, a new output does not have to fit the programs that are installed already. -/
def play (ui : Interface α) (alone_ : Bool := false) : IO Unit := do
  let stdin ← IO.getStdin
  let mut result : Result α := {}
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let action :: path :: tag :: route :: root :: keys := line.trimAscii.toString.splitOn " "
      | throw (IO.userError "incomplete client invocation")
    let dir := FilePath.mk root
    try
      result ← command ui alone_ result action dir (← entry dir path tag route keys)
      ui.report result.current
    catch err => throw (IO.userError s!"{dir}: {err}")
  IO.println (s!"Compared {result.accepted} publications ({result.fast} fast), " ++
    s!"{result.checked} incumbent checks, {result.refused} refused, {result.withheld} withheld.")

end LinkHistoryClients.Replay
