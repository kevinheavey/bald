import LinkDiscovery

private def pulls (dir : System.FilePath) : IO (List LinkDiscovery.Event) := do
  let rows ← IO.FS.lines (dir / "pulls")
  rows.toList.mapM fun row => do
    let [src,obj,sym] := row.splitOn " " | throw (IO.userError "malformed archive pull")
    return ⟨src,obj,LinkObjects.key (sym.toUTF8.toList.map UInt8.toNat)⟩

private def inspect (ordered : Bool) (dir : System.FilePath) (args : List String) : IO Nat := do
  let v ← LinkObjects.snapshot dir args
  let trace ← IO.FS.readFile (dir / "trace")
  let why ← IO.FS.readFile (dir / "why")
  let r ← IO.ofExcept (LinkDiscovery.parse trace why)
  let j ← IO.ofExcept (LinkDiscovery.image v r (← IO.FS.readBinFile (dir / "out")))
  if ordered then
    let es ← pulls dir
    unless LinkDiscovery.chronology j.val.source.input es do
      throw (IO.userError "archive chronology mismatch")
  if ← (dir / "historical").pathExists then
    let _ ← IO.ofExcept (LinkObjects.audit j.val [] (← IO.FS.readBinFile (dir / "historical")))
  return r.causes.length

def main (options : List String) : IO Unit := do
  let ordered := options == ["ordered"]
  unless ordered || options.isEmpty do throw (IO.userError "expected ordered or no options")
  let input ← IO.getStdin
  let mut links := 0
  let mut pulls := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let dir :: args := line.trimAscii.toString.splitOn " " | throw (IO.userError "missing snapshot")
    try
      pulls := pulls + (← inspect ordered dir args)
    catch e => throw (IO.userError s!"{dir}: {e}")
    links := links + 1
  unless links > 0 do throw (IO.userError "empty discovery trace")
  if ordered then IO.println s!"Matched {pulls} ordered extraction callbacks on {links} observed links."
  IO.println s!"Verified {links} production archive reports and executables, {pulls} member pulls."
