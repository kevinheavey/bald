import DynInvocation
import Lean.Data.Json
open Relr Relr.Dynamic Lean

private structure Capture where
  argv : List String
  files : List String
  deriving FromJson

private def rejected (r : Invocation.Request) (out : String) (b : ByteArray) : IO Unit := do
  if let .ok _ := Invocation.check r out b then
    throw (IO.userError s!"{out}: accepted altered command, output name or snapshot")

def main (args : List String) : IO Unit := do
  let [mir,path,mode] := args | throw (IO.userError "expected MIR, commands and mode")
  let text ← IO.FS.readFile mir
  unless MirExec.validate text do throw (IO.userError "retention MIR differs")
  let cases : List Capture ← IO.ofExcept (Json.parse (← IO.FS.readFile path) >>= fromJson?)
  unless !cases.isEmpty do throw (IO.userError "no commands")
  let mut total := 0
  for cap in cases do
    unless cap.files.all Invocation.leaf do throw (IO.userError "invalid file name")
    let fs ← cap.files.mapM fun (name : String) => do
      pure (name,← IO.FS.readBinFile name)
    let r : Invocation.Request := ⟨cap.argv,fs⟩
    let c ← IO.ofExcept (Invocation.parse r)
    let pr ← IO.ofExcept (Invocation.predict r)
    let b ← IO.FS.readBinFile c.output
    let e ← IO.ofExcept (Invocation.check r c.output b)
    let ds := ProofInput.libs e.providers
    let marked := Demand.marked c.job.opts pr.plan.os ds
    let some ids := MirExec.run MirExec.retain MirExec.prior ds.length (MirExec.usage marked)
        (MirExec.keys marked) | throw (IO.userError "retention fault")
    unless MirExec.namesAt marked ids == some pr.needed && pr.needed == e.result.mixed.dir.needed &&
        Publish.physical e.result.mixed == some pr.versions &&
        pr.plan.row.v == e.result.plan.row.v && pr.plan.row.f == e.result.plan.row.f &&
        pr.plan.payload == e.result.plan.payload do
      throw (IO.userError s!"{c.output}: command prediction differs")
    total := total + e.result.records.length
    if mode == "matrix" then
      rejected r "different.so" b
      rejected {r with files := fs.tail} c.output b
      rejected {r with files := fs ++ fs.take 1} c.output b
      rejected {r with argv := r.argv.map fun a => if a == "--gc-sections" then "--bad" else a} c.output b
      rejected {r with argv := r.argv.map fun a => if a == c.output then "different.so" else a}
        "different.so" b
      let shift := r.argv.take 4 ++ ["--section-start=.data=0x9000"] ++
        (r.argv.drop 4).filter (fun a => !a.startsWith "--section-start=")
      rejected {r with argv := shift} c.output b
  IO.println s!"Command prediction: {cases.length} links and {total} records"
