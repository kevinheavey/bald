import IndexedList
import DynRustCode
open Relr.Dynamic.Rust

private def checkBody {α : Type} [DecidableEq α] (root : String)
    (b : Body α) : IO (Nat × Nat) := do
  let text ← IO.FS.readFile (root ++ "/" ++ b.file ++ ".mir")
  let some rows := extract text b.signature | throw (IO.userError s!"missing {b.signature}")
  unless b.accept text do
    for (i,r) in rows.indexed do
      if decodeBlock b.dict r != b.code[i]? then
        throw (IO.userError s!"MIR drift in {b.signature} at bb{i}: {r}")
    throw (IO.userError s!"block count mismatch for {b.signature}")
  let mut tests := 0
  for (i,r) in rows.indexed do
    for (j,s) in r.indexed do
      let changed := r.set j ("invalid " ++ s)
      if decodeBlock b.dict changed == b.code[i]? then
        throw (IO.userError s!"instruction change accepted in bb{i}")
      tests := tests+1
    if let some last := r.getLast? then
      if last.startsWith "switchInt" then
        let changed := r.set (r.length-1) (last.replace "otherwise: bb" "otherwise: bb99")
        if decodeBlock b.dict changed == b.code[i]? then
          throw (IO.userError s!"switch change accepted in bb{i}")
        tests := tests+1
  return (rows.length,tests)

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected MIR directory")
  let checks := [checkBody dir MetaOp.body,checkBody dir RetainOp.body,
    checkBody dir IdentityOp.body,checkBody dir KindOp.body,checkBody dir VersionOp.body,
    checkBody dir KeyOp.body,checkBody dir RefOp.body,checkBody dir MemberOp.body,
    checkBody dir GoneOp.body,checkBody dir PolicyOp.body,checkBody dir TypedOp.body,
    checkBody dir ResolveOp.body,checkBody dir RefsOp.body,checkBody dir PriorOp.body]
  let counts ← checks.mapM id
  IO.println s!"Lean decoded {checks.length} Rust bodies, {(counts.map Prod.fst).foldl Nat.add 0} blocks and rejected {(counts.map Prod.snd).foldl Nat.add 0} changes"
