import RelrComparison

open Relr Relr.Elf Relr.Mixed

private def fields : List Nat → IO (List Field)
  | [] => pure []
  | p :: k :: v :: rest => do
    let kind ← match k with
      | 0 => pure Kind.fixed
      | 1 => pure Kind.explicit
      | 2 => pure Kind.implicit
      | _ => throw (IO.userError "unknown field kind")
    return ⟨p, kind, v⟩ :: (← fields rest)
  | _ => throw (IO.userError "incomplete field")

structure Snapshot where
  path : String
  width : Nat
  fields : Nat
  ops : Nat
  result : List Observation

private def verify (strict : Bool) (line : String) : IO Snapshot := do
  let [path, mode, tag, target, data] := line.trim.splitOn "|"
    | throw (IO.userError "malformed manifest line")
  unless ["fresh", "replaced", "initial", "fallback"].contains mode && ["0","1"].contains tag do
    throw (IO.userError s!"bad manifest at {path}")
  let some anchor := target.toNat? | throw (IO.userError "missing target address")
  let fs ← fields (← (data.splitOn ",").mapM fun x => do
    let some n := x.toNat? | throw (IO.userError s!"bad number at {path}")
    pure n)
  let b ← IO.FS.readBinFile path
  match audit b fs (tag == "1") strict anchor with
  | .ok (e, result) => return ⟨path, e.width, fs.length, e.ops.length, result⟩
  | .error reason =>
    if reason != "certificate rejected" then throw (IO.userError s!"{path}: {reason}")
  -- On rejection identify each failed condition for the negative controls.
  let e ← match parse b with
    | .ok e => pure e
    | .error reason => throw (IO.userError s!"{path}: {reason}")
  let wire := payload b e.relr
  let initial := field b e
  let norm := normalize e.width fs
  let results := [
    ("tag", e.relr.isSome == (tag == "1")),
    ("packed sites", readWire e.width false wire == packedSites fs),
    ("canonical", !strict || wire == canonicalWire e.width fs wire.length),
    ("incremental", !strict || e.width != 8 || readIncremental wire == some (packedSites fs)),
    ("metadata overlap", fs.all (clear b e)),
    ("fields", separated e.width norm),
    ("addends", norm.all (sourceOk e.width initial)),
    ("actions", decide (ordered e.ops = expected norm))]
  let reasons := (results.filter fun t => !t.2).map Prod.fst
  throw (IO.userError s!"{path}: certificate rejected {reasons}")

private def collect (stream : IO.FS.Stream) (strict : Bool) : IO (Array Snapshot) := do
  let mut files := #[]
  let mut slots := 0
  let mut actions := 0
  repeat
    let line ← stream.getLine
    if line.isEmpty then break
    let image ← verify strict line
    slots := slots + image.fields
    actions := actions + image.ops
    files := files.push image
  unless files.size > 0 && slots > 0 do throw (IO.userError "empty corpus")
  IO.println s!"Checked {files.size} ELF images, {slots} fields, {actions} dynamic relocations"
  return files

private def compareGroup (w states : Nat) (bald gnu : Array Snapshot) : IO Unit := do
  let routes := if w == 8 then 2 else 1
  unless gnu.size == 2*states && bald.size == routes*gnu.size do
    throw (IO.userError s!"incomplete ELF{8*w} history")
  for i in [:states] do
    let some base := gnu[i]? | throw (IO.userError "missing reference")
    for index in [i, i+states] do
      let some other := gnu[index]? | throw (IO.userError "missing reference")
      for route in [:routes] do
        let some link := bald[routes*index+route]? | throw (IO.userError "missing link")
        unless link.width == w && other.width == w && other.result == base.result &&
            link.result == base.result do
          throw (IO.userError s!"different observations in {base.path}, {other.path} or {link.path}")
  IO.println s!"Equivalent ELF{8*w} observations across all routes for {states} source states"

def main (args : List String) : IO Unit := do
  match args with
  | [] => discard <| collect (← IO.getStdin) true
  | ["reference"] => discard <| collect (← IO.getStdin) false
  | [n, plain, reference] =>
    let some states := n.toNat? | throw (IO.userError "bad history length")
    let check := fun (path : String) strict => do
      let file ← IO.FS.Handle.mk path .read
      collect (IO.FS.Stream.ofHandle file) strict
    let fresh ← check reference false
    let links ← check plain true
    let some first := links[0]? | throw (IO.userError "empty links")
    compareGroup first.width states links fresh
  | _ => throw (IO.userError "expected a state count and two manifest paths")
