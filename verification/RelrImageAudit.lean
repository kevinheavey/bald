import RelrObjects
import RelrRustHistory
import RelrParsedRecords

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

/-- Exercise the compiled functions on every Bald image. Compare the
encoder with the actual padding and the signed addends with the manifest.
Replay a replacement of all packed records in reverse input order. The
check uses a nonempty prior queue to catch accidental clearing. -/
private def compiler (b : ByteArray) (e : Parsed) (fs : List Field) : IO Unit := do
  let xs := packedSites fs
  let some words := (RustEncode.Mir.encode Refinement.sorted e.width (xs.reverse ++ xs)).2
    | throw (IO.userError "extracted encoder failed")
  let wire := payload b e.relr
  unless serialize e.width false (words ++ List.replicate (wire.length / e.width - words.length) 1) == wire do
    throw (IO.userError "wrong encoder output")
  if e.width != 8 then return
  let raw := Metadata.rawReader b e
  unless RustTables.relativesMir raw 8 == some (Metadata.requested 8 fs) do
    throw (IO.userError "wrong reopened implicit addends")
  let some t := e.relr | return
  let some (.found (addr, size) sites) := RustTables.tableMir raw
    | throw (IO.userError "missing table")
  unless sites == xs do throw (IO.userError "wrong decoded addresses")
  let d : FileHistory.Layout := ⟨xs, fun p => (Mapping.offsetOf e.segments p).getD 0,
    b.size, addr+8, size+8⟩
  let rs : List History.Record := (Metadata.implicitFields fs).reverse.map fun r =>
    ⟨r.site, r.addend, true, 0⟩
  let prior : List Store.Write := [⟨0, [127, 69, 76, 70]⟩]
  let replace := fun cap => RustEdit.fileTransaction raw d t.address cap
    (fun _ => true) rs (fun _ => true) prior
  let bs := serialize 8 false words
  let some actual := replace t.size | throw (IO.userError "replacement failed")
  let expected := RustEdit.accept d t.address prior rs bs
  unless actual.status == expected.status && actual.writes == expected.writes &&
      actual.remaining.map List.length == some 0 do
    throw (IO.userError "replacement queue differs")
  if !bs.isEmpty then
    let some fail := replace (bs.length - 1) | throw (IO.userError "short reservation failed")
    unless fail.status == .tooLarge && fail.writes == prior && fail.remaining.isNone do
      throw (IO.userError "short reservation changed the checkpoint")

private def verify (strict fromObjects : Bool) (line : String) : IO Snapshot := do
  let path :: mode :: tag :: target :: data :: extra := line.trimAscii.toString.splitOn "|"
    | throw (IO.userError "malformed manifest line")
  unless ["fresh", "replaced", "initial", "fallback"].contains mode && ["0","1"].contains tag do
    throw (IO.userError s!"bad manifest at {path}")
  let some anchor := target.toNat? | throw (IO.userError "missing target address")
  let fs ← fields (← (data.splitOn ",").mapM fun x => do
    let some n := x.toNat? | throw (IO.userError s!"bad number at {path}")
    pure n)
  let b ← IO.FS.readBinFile path
  let checked ← if fromObjects then do
      let [dir] := extra | throw (IO.userError "expected object directory")
      let objects ← ["entry", "north", "east", "south", "west"].mapM fun name =>
        IO.FS.readBinFile (System.FilePath.mk dir / (name ++ ".o"))
      pure (Objects.auditObjects b objects fs (tag == "1") strict anchor)
    else do
      unless extra.isEmpty do throw (IO.userError "unexpected manifest fields")
      pure (audit b fs (tag == "1") strict anchor)
  match checked with
  | .ok (e, result) =>
    if strict then compiler b e (if fromObjects then physical fs else fs)
    return ⟨path, e.width, fs.length, e.ops.length, result⟩
  | .error reason =>
    if reason != "certificate rejected" then throw (IO.userError s!"{path}: {reason}")
  -- On rejection identify each failed condition for the negative controls.
  let e ← match parse b with
    | .ok e => pure e
    | .error reason => throw (IO.userError s!"{path}: {reason}")
  let fs := if fromObjects then physical fs else fs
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

private def collect (stream : IO.FS.Stream) (strict : Bool) (fromObjects : Bool) : IO (Array Snapshot) := do
  let mut files := #[]
  let mut slots := 0
  let mut actions := 0
  repeat
    let line ← stream.getLine
    if line.isEmpty then break
    let image ← verify strict fromObjects line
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

def auditImages (args : List String) : IO Unit := do
  let (fromObjects, args) := match args with
    | "objects" :: rest => (true, rest)
    | _ => (false, args)
  match args with
  | [] => discard <| collect (← IO.getStdin) true fromObjects
  | ["reference"] => discard <| collect (← IO.getStdin) false fromObjects
  | [n, plain, reference] =>
    let some states := n.toNat? | throw (IO.userError "bad history length")
    let check := fun (path : String) strict => do
      let file ← IO.FS.Handle.mk path .read
      collect (IO.FS.Stream.ofHandle file) strict fromObjects
    let fresh ← check reference false
    let links ← check plain true
    let some first := links[0]? | throw (IO.userError "empty links")
    compareGroup first.width states links fresh
  | _ => throw (IO.userError "expected a state count and two manifest paths")
