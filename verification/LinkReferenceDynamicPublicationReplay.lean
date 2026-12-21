import LinkReferenceDynamicPublication
import Lean.Data.Json

open Relr Relr.Dynamic LinkReference.Dynamic.Publication Lean

private structure Capture where
  argv : List String
  files : List String
  reference : Option String
  nativeOrder : Option Bool
  deriving FromJson

private def edits {r b} (a : Certificate r b) : IO Unit := do
  let ref := a.pair.reference
  let img ← IO.ofExcept (Parity.parseObject ⟨ref,0,none⟩)
  let tab ← IO.ofExcept (Portable.span img.src img.hdr false)
  let native ← IO.ofExcept (Portable.span a.native.result.image.src a.native.result.image.hdr false)
  for offset in [0,8,12,16] do
    let p := tab.base+offset
    let changed := ref.set! p (ref.get! p ^^^ 1)
    if let .ok rs := readRows changed then
      if Matches a.pair a.native rs then throw (IO.userError "accepted changed reference row")
    let q := native.base+offset
    if let .ok _ := check r (b.set! q (b.get! q ^^^ 1)) then
      throw (IO.userError "accepted changed native row")
  if Matches a.pair a.native a.rows.tail then throw (IO.userError "accepted missing record")
  if Matches a.pair a.native (a.rows ++ a.rows.take 1) then
    throw (IO.userError "accepted repeated record")

def main (args : List String) : IO Unit := do
  let [mir,path,mode] := args | throw (IO.userError "expected retention MIR, command list and mode")
  unless mode == "matrix" || mode == "verify" do throw (IO.userError "unknown replay mode")
  let text ← IO.FS.readFile mir
  unless MirExec.validate text do throw (IO.userError "retention MIR differs")
  let cases : List Capture ← IO.ofExcept (Json.parse (← IO.FS.readFile path) >>= fromJson?)
  unless !cases.isEmpty do throw (IO.userError "no commands")
  let mut total := 0
  let mut ordered := 0
  for cap in cases do
    unless cap.files.all Invocation.leaf do
      throw (IO.userError "invalid file name")
    let fs ← cap.files.mapM fun (name : String) => do pure (name,← IO.FS.readBinFile name)
    let r : Invocation.Request := ⟨cap.argv,fs⟩
    let c ← IO.ofExcept (Invocation.parse r)
    let b ← IO.FS.readBinFile c.output
    let a ← IO.ofExcept ((check r b).mapError (fun err => c.output ++ ": " ++ err))
    if mode == "matrix" then
      let some ref := cap.reference | throw (IO.userError "missing reference output")
      unless Invocation.leaf ref do throw (IO.userError "invalid reference path")
      unless a.pair.reference == (← IO.FS.readBinFile ref) do
        throw (IO.userError s!"{c.output}: fresh link differs from the reference CLI")
      if cap.nativeOrder == some true then
        let _ ← IO.ofExcept (Invocation.check r c.output a.pair.reference)
        ordered := ordered+1
      edits a
    let ds := ProofInput.libs a.native.providers
    let seq := Demand.marked c.job.opts a.native.result.plan.os ds
    let some ids := MirExec.execute text ds.length (MirExec.usage seq) (MirExec.keys seq)
      | throw (IO.userError "retention fault")
    unless MirExec.namesAt seq ids == some a.pair.left.main.dir.needed do
      throw (IO.userError "retention differs in the reference output")
    total := total+a.rows.length
  IO.println s!"Lean and Bald matched on {cases.length} commands and {total} input records"
  if mode == "matrix" then
    IO.println s!"{ordered} Lean outputs passed the ordered check. Rejected {10*cases.length} edits."
