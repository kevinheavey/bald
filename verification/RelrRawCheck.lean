import RelrRawEpoch
import RelrRawReuse

/-!
Each record names binary files only. No field addresses, relocation
kinds, tag hints, counts, signatures or link addresses are supplied.
-/
open Relr.Elf.Raw

private def read (name : String) := IO.FS.readBinFile name

private def objects (dir : String) : IO (List ByteArray) :=
  ["entry", "north", "east", "south", "west"].mapM fun name =>
    IO.FS.readBinFile (System.FilePath.mk dir / (name ++ ".o"))

private def group (dir pub fresh : String) (others : List String) : IO Candidate := do
  let extra ← match others with
    | [] => pure []
    | gnu :: more => do
      let refs ← more.mapM fun name => do pure (true, ← read name)
      pure ((false, ← read gnu) :: refs)
  return ⟨← read pub, ← objects dir, ← read fresh, extra⟩

private def success {α : Type} (r : Except String α) : IO α :=
  match r with
  | .error reason => throw (IO.userError reason)
  | .ok x => pure x

private def rejection {α : Type} (r : Except String α) (reason : String) : IO Unit := do
  match r with
  | .error message =>
    if reason.isEmpty || (message.splitOn reason).length < 2 then
      throw (IO.userError s!"expected '{reason}', got '{message}'")
  | .ok _ => throw (IO.userError s!"accepted negative control, expected '{reason}'")

private structure Summary where
  prior : Option Snapshot := none
  accepted : Nat := 0
  refused : Nat := 0
  withdrawn : Nat := 0
  images : Nat := 0
  slots : Nat := 0
  controls : Nat := 0

-- Only a missing file counts as withdrawn. Preserve permission and I/O errors.
private def visible (path : System.FilePath) : IO Bool := do
  try
    let _ ← path.metadata
    return true
  catch e =>
    match e with
    | .noFileOrDirectory .. => return false
    | _ => throw e

-- Compare the static decision against a complete second audit. In the
-- negative case, even dropping canonical-encoding checks cannot help.
private def checkReuse (before after pub : String) (expected : Bool) : IO Unit := do
  let file ← read pub
  let old ← success (inspect file (← objects before) true)
  let inputs ← objects after
  let decision ← success (reusable file old inputs)
  unless decision == expected do throw (IO.userError "wrong reuse decision")
  if decision then
    let current ← success (inspect file inputs true)
    unless current.out == old.out do throw (IO.userError "reused changed observations")
  else
    for strict in [true, false] do
      rejection (inspect file inputs strict) "certificate rejected"

private def checkLine (s : Summary) (tokens : List String) : IO Summary := do
  let control := { s with controls := s.controls + 1 }
  match tokens with
  | ["reuse", before, after, pub] =>
    checkReuse before after pub true
    return control
  | ["stale", before, after, pub] =>
    checkReuse before after pub false
    return control
  | ["withdrawn", name] =>
    let next ← success (advance s.prior (.withdraw (← visible name)))
    return { s with prior := next, withdrawn := s.withdrawn + 1 }
  | ["reject-withdrawal", name] =>
    rejection (advance s.prior (.withdraw (← visible name))) "withdrawal left published file"
    return control
  | ["reject-orphan", name] =>
    rejection (advance s.prior (.attempt (.refuse (← read name)))) "refusal before initial image"
    return control
  | ["refused", name] =>
    let next ← success (advance s.prior (.attempt (.refuse (← read name))))
    return { s with prior := next, refused := s.refused + 1 }
  | ["reject-refusal", name] =>
    rejection (step s.prior (.refuse (← read name))) "refusal changed published bytes"
    return control
  | ["reject-fresh", dir, pub, fresh, reason] =>
    let g ← group dir pub fresh []
    let _ ← success (inspect g.file g.inputs true)
    rejection (publish g) reason
    return control
  | ["reject", dir, name, reason] =>
    rejection (inspect (← read name) (← objects dir) true) reason
    return control
  | ["reject-gnu", dir, name, reason] =>
    rejection (inspect (← read name) (← objects dir) false) reason
    return control
  | [mode, dir, name] =>
    unless mode == "accept" || mode == "accept-gnu" do throw (IO.userError "unknown positive control")
    let _ ← success (inspect (← read name) (← objects dir) (mode == "accept"))
    return control
  | mode :: dir :: pub :: fresh :: extra =>
    unless ["initial", "replaced", "fallback"].contains mode do throw (IO.userError "unknown event")
    if mode != "initial" && s.prior.isNone then throw (IO.userError "missing initial image")
    let g ← group dir pub fresh extra
    let some next ← success (advance (if mode == "initial" then none else s.prior) (.attempt (.publish g)))
      | throw (IO.userError "missing successful publication")
    let n := 2 + extra.length
    return { s with
      prior := some next
      accepted := s.accepted + 1
      images := s.images + n
      slots := s.slots + n * next.view.fields.length }
  | _ => throw (IO.userError "malformed record")

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected one event file")
  let mut s : Summary := {}
  let mut i := 0
  for line in ← IO.FS.lines path do
    i := i + 1
    try s ← checkLine s (line.splitOn "|")
    catch e => throw (IO.userError s!"{path}:{i}: {e}")
  if s.accepted == 0 && s.controls == 0 then throw (IO.userError "empty event file")
  IO.println s!"Checked {s.images} raw images, {s.slots} slots, {s.accepted} publications, {s.refused} refusals, {s.controls} controls, {s.withdrawn} withdrawals"
