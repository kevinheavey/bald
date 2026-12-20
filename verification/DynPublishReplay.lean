import DynPublish
open Relr Relr.Dynamic Publish Flow.Input

private def edit (b : ByteArray) (p : Nat) := b.set! p (b.get! p ^^^ 1)

def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "expected directory")
  let path := fun f => root ++ "/" ++ f
  let entry ← IO.FS.readBinFile (path "entry.o")
  let providers ← "fabl".toList.mapM fun k => do
    let b ← IO.FS.readBinFile (path (String.singleton k ++ ".so"))
    let img ← IO.ofExcept (Mixed.image ⟨b,0,none⟩)
    pure (k,Select.library img k.toNat false)
  let lines := (← IO.FS.readFile (path "manifest")).trimAscii.toString.splitOn "\n"
  unless lines.length == 64 do throw (IO.userError "missing links")
  let mut total := 0
  let mut rejected := 0
  for line in lines do
    let [name,mode,seq,start,report,needed,order] := line.splitOn " "
      | throw (IO.userError "bad command")
    let some va := start.toNat? | throw (IO.userError "bad base")
    let cmd : Link.Cmd := {lld := mode == "ld.lld",report := report == "1",
                           start := if va == 0 then none else some va}
    let c : Demand.Options := ⟨cmd,true,[],needed == "1"⟩
    let ar ← IO.FS.readBinFile (path (seq ++ ".a"))
    let x ← IO.ofExcept (Link.input cmd entry ar)
    let ds := order.toList.filterMap (fun k => providers.lookup k)
    let b ← IO.FS.readBinFile (path name)
    let res ← IO.ofExcept ((verify c x ds b).mapError (fun e => line ++ ": " ++ e))
    unless res.records.length == 9 && res.plan.files.flatten.length == 9 &&
        (res.plan.files.flatten.filter (·.sym.dynamic)).length == 5 do
      throw (IO.userError "expected five external and four relative words")
    total := total + res.records.length
    let tab ← IO.ofExcept (Portable.span res.image.src res.image.hdr false)
    let some v := res.mixed.dir.ts.lookup 0x6ffffff0 | throw (IO.userError "no versions")
    let some off := Mapping.mapRange res.mixed.dir.ss b.size v 8 | throw (IO.userError "unmapped")
    let swapped := (b.set! (off+2) (b.get! (off+4))).set! (off+4) (b.get! (off+2))
    let _ ← IO.ofExcept (Mixed.image ⟨swapped,0,none⟩)
    let changes := [swapped,edit b (res.plan.row.f+8),edit b (tab.base+4*24+12)]
    for changed in changes do
      if let .ok _ := verify c x ds changed then throw (IO.userError "edited binding accepted")
    if let .ok _ := verify c x ds.reverse b then throw (IO.userError "wrong winner accepted")
    rejected := rejected + changes.length+1
  IO.println s!"Versioned archive publication: {lines.length} links, {total} records and {rejected} rejected changes"
