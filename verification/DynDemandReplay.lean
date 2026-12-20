import DynDemand
open Relr Relr.Dynamic Demand Flow.Input

private def read (f : String) : IO Mixed.Image := do
  let b ← IO.FS.readBinFile f
  IO.ofExcept (Mixed.image ⟨b,0,none⟩)

def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "expected directory")
  let path := fun f => root ++ "/" ++ f
  let entry ← IO.FS.readBinFile (path "entry.o")
  let ar ← IO.FS.readBinFile (path "lib.a")
  let providers ← "whfdcuty".toList.mapM fun k => do
    let img ← read (path (String.singleton k ++ ".so"))
    pure (k,Select.library img k.toNat false)
  let lines := (← IO.FS.readFile (path "manifest")).trimAscii.toString.splitOn "\n"
  unless lines.length == 96 do throw (IO.userError "missing links")
  let mut checked := 0
  for line in lines do
    let [name,mode,gc,force,script,needed,order] := line.splitOn " "
      | throw (IO.userError "bad command")
    let cmd : Link.Cmd := {lld := mode == "ld.lld",forced := if force == "-" then [] else [string force]}
    let c : Demand.Options := ⟨cmd,gc == "1",if script == "1" then [string "t"] else [],needed == "1"⟩
    let x ← IO.ofExcept (Link.input cmd entry ar)
    let ds := order.toList.filterMap (fun k => providers.lookup k)
    let img ← read (path name)
    let .ok os := verify c x ds img | do
      let os ← IO.ofExcept (Link.units cmd x)
      let want := (scope c os ds).map Select.Library.soname
      throw (IO.userError s!"{line}: expected {want}, found {img.dir.needed}")
    unless os.length == (if force == "x" then 3 else 2) do throw (IO.userError "wrong archive choice")
    if let .ok _ := verify c x ds.reverse img then throw (IO.userError "accepted reversed providers")
    if let .ok _ := verify {c with asNeeded := !c.asNeeded} x ds img then
      throw (IO.userError "accepted changed policy")
    checked := checked + img.dir.needed.length
  IO.println s!"Extracted DSO demand: {lines.length} links, {checked} DT_NEEDED entries, {lines.length*2} rejected changes"
