import DynProof
import Lean.Data.Json
open Relr Relr.Dynamic ProofInput Flow.Input Lean

private structure LinkCase where
  output : String
  roots : List String
  groups : List (List String)
  externals : List String
  libraries : List String
  forced : List String
  whole : Bool
  lld : Bool
  report : Bool
  asNeeded : Bool
  start : Option Nat
  deriving FromJson

private def load (r : LinkCase) : IO Job := do
  let cmd : Link.Cmd :=
    { lld := r.lld, report := r.report, whole := r.whole,
      start := r.start, forced := r.forced.map string }
  let fs ← r.externals.mapM fun (p : String) => do
    pure (p.toUTF8.data.toList.map UInt8.toNat,← IO.FS.readBinFile p)
  let groups ← r.groups.mapM fun g => g.mapM fun (p : String) => do
    let b ← IO.FS.readBinFile p
    let dir := ((System.FilePath.mk p).parent.map toString).getD ""
    pure (Thin.Input.mk b (Thin.magic b true) (dir.toUTF8.data.toList.map UInt8.toNat) fs)
  return ⟨⟨cmd,true,[],r.asNeeded⟩,← r.roots.mapM (fun (p : String) => IO.FS.readBinFile p),
    groups,← r.libraries.mapM (fun (p : String) => IO.FS.readBinFile p)⟩

def main (args : List String) : IO Unit := do
  let [mir,path,mode] := args | throw (IO.userError "expected MIR, JSON request array and mode")
  let text ← IO.FS.readFile mir
  unless MirExec.validate text do throw (IO.userError "MIR operand or control mismatch")
  let requests : List LinkCase ← IO.ofExcept (Json.parse (← IO.FS.readFile path) >>= fromJson?)
  unless !requests.isEmpty do throw (IO.userError "empty request list")
  let mut total := 0
  let mut rejected := 0
  for r in requests do
    let j ← load r
    let b ← IO.FS.readBinFile r.output
    let e ← IO.ofExcept ((ProofInput.check j b).mapError (fun err => r.output ++ ": " ++ err))
    let ds := libs e.providers
    let marked := Demand.marked j.opts e.result.plan.os ds
    let some ids := MirExec.run MirExec.retain MirExec.prior ds.length (MirExec.usage marked)
        (MirExec.keys marked) | throw (IO.userError "retention fault")
    unless MirExec.namesAt marked ids == some e.result.mixed.dir.needed do
      throw (IO.userError "MIR retention differs from loaded bytes")
    total := total+e.result.records.length
    if mode == "matrix" then
      let expectError := fun x y => do
        if let .ok _ := ProofInput.check x y then throw (IO.userError s!"{r.output}: edit accepted")
      let t ← IO.ofExcept (Portable.span e.result.image.src e.result.image.hdr false)
      let edited := b.set! t.base (b.get! t.base ^^^ 1)
      expectError j edited
      expectError {j with libraries := j.libraries.reverse} b
      expectError {j with roots := j.roots.tail} b
      expectError {j with roots := ByteArray.empty :: j.roots.tail} b
      expectError {j with libraries := ByteArray.empty :: j.libraries.tail} b
      expectError {j with archives := j.archives.map (·.map (fun a => {a with ar := ByteArray.empty}))} b
      rejected := rejected+6
      if !r.externals.isEmpty then
        expectError {j with archives := j.archives.map (·.map (fun a => {a with fs := []}))} b
        rejected := rejected+1
  IO.println s!"Input-to-output check: {requests.length} links and {total} relocation records, {rejected} rejected changes"
