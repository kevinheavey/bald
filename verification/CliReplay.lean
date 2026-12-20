import CliArgs
import CliGroups
import CliSlots

open CliMode CliArgs

private def diagnostic : Conflict → String
  | .relocShared => "-r and -shared may not be used together"
  | .relocPie => "-r and -pie may not be used together"
  | .sharedPie => "-shared and -pie may not be used together"
  | .relocDynamic => "unresolved conflict"

private def message : CliArgs.Error → String
  | .missing w => s!"{w} requires an argument"
  | .outside w => s!"unsupported replay word {w}"
  | .unsupportedCopy => "unknown argument: --copy-dt-needed-entries"
  | .underflow => "--pop-state has no matching --push-state"
  | .conflict c => diagnostic c

private def name : Kind → String
  | .exe => "Executable"
  | .pie => "Pie"
  | .reloc => "Relocatable"
  | .shared => "Shared"

private def predict (lld : Bool) (ws : List String) : Except CliArgs.Error String := do
  let arity : CliGroups.Arity := fun w _ => if ["-o", "-l", "-z"].contains w then 1 else 0
  let groups := CliGroups.split arity ws
  let es ← read (groups.options.flatMap fun g => g.head :: g.values)
  let s ← eval { mode := initial lld } es
  -- A visible separator stops the scan in both drivers. Only GNU accepts it.
  if lld && !groups.rest.isEmpty then return "error unknown argument: --"
  let k ← match finish s.mode with
    | .ok k => pure k
    | .error .relocDynamic =>
      -- The ELF diagnostic pass expands resolve's general conflict.
      match s.mode with
      | .lld true .. => throw (.conflict .relocShared)
      | _ => throw (.conflict .relocPie)
    | .error c => throw (.conflict c)
  let libs := (effective k s).map fun (n, f) =>
    s!"{n}:{f.archive.toNat}{f.whole.toNat}{f.needed.toNat}{f.copy.toNat}"
  let left := match s.mode with
    | .gnu _ seen => seen && k != .shared
    | _ => false
  let policy := CliPolicy.render lld left s.policy
  return String.intercalate " " (name k :: s.output :: "None 20 Both" :: policy :: libs)

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let driver :: ws := (line.dropEnd 1).toString.splitOn "\t" | throw (IO.userError "no driver")
    if driver == "ld.lld" then
      if let some cs := ws.mapM CliSlots.parse then
        let row := CliSlots.predict cs
        IO.println (if row.startsWith "error " then row else row ++ " " ++ CliPolicy.render true false {})
        continue
    match predict (driver == "ld.lld") ws with
    | .ok row => IO.println row
    | .error (.outside w) => throw (IO.userError s!"outside fragment: {w}")
    | .error e => IO.println s!"error {message e}"
