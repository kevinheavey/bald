import LinkReferenceDynamicPublication
import Lean.Data.Json

open Relr Relr.Dynamic LinkReference.Dynamic.Publication Lean

private structure Capture where
  argv : List String
  files : List String
  reference : Option String
  nativeOrder : Option Bool
  moved : Option Bool
  reordered : Option Bool
  deriving FromJson

private def changedTable {r b} (a : Certificate r b) (pos : Nat) (mask : UInt8 := 1) : IO Unit := do
  let bytes := a.pair.reference
  let edited := bytes.set! pos (bytes.get! pos ^^^ mask)
  if let .ok l := Mixed.image ⟨edited,0,none⟩ then
    if Tables l a.native.result.mixed (base a.pair) a.native.result.plan.row.v then
      throw (IO.userError "accepted changed symbol or version")

private def edits {r b} (a : Certificate r b) : IO Nat := do
  let ref := a.pair.reference
  let img ← IO.ofExcept (Parity.parseObject ⟨ref,0,none⟩)
  let tab ← IO.ofExcept (Portable.span img.src img.hdr false)
  let native ← IO.ofExcept (Portable.span a.native.result.image.src a.native.result.image.hdr false)
  let l := image a.pair.left.main
  let mut count := 0
  let some va := l.dir.ts.lookup 0x6ffffff0 | throw (IO.userError "missing versym")
  let some vers := Mapping.mapRange l.dir.ss ref.size va (2*l.raw.length)
    | throw (IO.userError "unmapped versym")
  for i in [1:l.raw.length] do
    for off in [4,5,8,16] do
      changedTable a (l.off+24*i+off)
      count := count+1
    changedTable a (vers+2*i)
    changedTable a (vers+2*i+1) 128
    count := count+2
  let n := a.native.result.mixed
  let some ws := Publish.physical l | throw (IO.userError "missing Lean version words")
  let some vs := Publish.physical n | throw (IO.userError "missing native version words")
  -- Test the index relation itself, independent of the decoded version
  -- names. Neither coalescing providers nor splitting one class is valid.
  for (i,w) in ws.indexed do
    if w < 2 then continue
    let split := if ws.count w > 1 then [0x7ffe] else []
    let others := ws.eraseDups.filter fun v => v ≥ 2 && v != w
    for v in split ++ others do
      if VersionWords l n (ws.set i v) vs then
        throw (IO.userError "accepted changed version classes")
      count := count+1
  let plan := a.native.result.plan
  for k in [:plan.payload.length] do
    let addr := plan.row.v+k
    if touched a.pair.right.main addr then continue
    let some pos := Mapping.mapRange n.dir.ss b.size addr 1
      | throw (IO.userError "unmapped native literal")
    if let .ok _ := check r (b.set! pos (b.get! pos ^^^ 1)) then
      throw (IO.userError "accepted changed native literal")
    count := count+1
  -- Replace a live import index by another *valid* one. Also try
  -- redirecting each internal pointer individually.
  for q in a.rows do
    let offset := if q.index == 0 then 16 else 12
    let p := tab.base+24*q.ordinal+offset
    let value := if q.index == 0 then ref.get! p ^^^ 8 else if q.index == 1 then 2 else 1
    let changed := ref.set! p value
    if let .ok rs := readRows changed then
      if Matches a.pair a.native rs then throw (IO.userError "accepted redirected relocation")
    count := count+1
  for i in [1:n.raw.length] do
    let p := n.off+24*i+8
    if let .ok _ := check r (b.set! p (b.get! p ^^^ 1)) then
      throw (IO.userError "accepted changed native symbol value")
    count := count+1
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
  return count+10

def main (args : List String) : IO Unit := do
  let [mir,path,mode] := args | throw (IO.userError "expected retention MIR, command list and mode")
  unless mode == "matrix" || mode == "verify" do throw (IO.userError "unknown replay mode")
  let text ← IO.FS.readFile mir
  unless MirExec.validate text do throw (IO.userError "retention MIR differs")
  let cases : List Capture ← IO.ofExcept (Json.parse (← IO.FS.readFile path) >>= fromJson?)
  unless !cases.isEmpty do throw (IO.userError "no commands")
  let mut total := 0
  let mut ordered := 0
  let mut moved := 0
  let mut reordered := 0
  let mut rejected := 0
  for cap in cases do
    unless cap.files.all Invocation.leaf do
      throw (IO.userError "invalid file name")
    let fs ← cap.files.mapM fun (name : String) => do pure (name,← IO.FS.readBinFile name)
    let r : Invocation.Request := ⟨cap.argv,fs⟩
    let c ← IO.ofExcept (Invocation.parse r)
    let b ← IO.FS.readBinFile c.output
    let a ← IO.ofExcept ((check r b).mapError (fun err => c.output ++ ": " ++ err))
    let differentBase := base a.pair != a.native.result.plan.row.v
    let n := a.native.result.mixed
    let differentSlots := indices (image a.pair.left.main) n != List.range n.raw.length
    if differentBase then moved := moved+1
    if differentSlots then reordered := reordered+1
    if mode == "matrix" then
      unless cap.moved == some differentBase && cap.reordered == some differentSlots do
        throw (IO.userError s!"{c.output}: unexpected placement or symbol order")
      let some ref := cap.reference | throw (IO.userError "missing reference output")
      unless Invocation.leaf ref do throw (IO.userError "invalid reference path")
      unless a.pair.reference == (← IO.FS.readBinFile ref) do
        throw (IO.userError s!"{c.output}: fresh link differs from the reference CLI")
      if cap.nativeOrder == some true then
        let _ ← IO.ofExcept (Invocation.check r c.output a.pair.reference)
        ordered := ordered+1
      rejected := rejected + (← edits a)
    let ds := ProofInput.libs a.native.providers
    let seq := Demand.marked c.job.opts a.native.result.plan.os ds
    let some ids := MirExec.execute text ds.length (MirExec.usage seq) (MirExec.keys seq)
      | throw (IO.userError "retention fault")
    unless MirExec.namesAt seq ids == some a.pair.left.main.dir.needed do
      throw (IO.userError "retention differs in the reference output")
    total := total+a.rows.length
  IO.println s!"Lean and Bald matched on {cases.length} commands and {total} input records"
  IO.println s!"Different data bases in {moved} commands and different symbol slots in {reordered}"
  if mode == "matrix" then
    IO.println s!"{ordered} Lean outputs passed the ordered check. Rejected {rejected} edits."
