import LinkDiscovery

private def inspect (dir : System.FilePath) (args : List String) : IO Nat := do
  let v ← LinkObjects.snapshot dir args
  let trace ← IO.FS.readFile (dir / "trace")
  let why ← IO.FS.readFile (dir / "why")
  let r ← IO.ofExcept (LinkDiscovery.parse trace why)
  let j ← IO.ofExcept (LinkDiscovery.image v r (← IO.FS.readBinFile (dir / "out")))
  if ← (dir / "historical").pathExists then
    let _ ← IO.ofExcept (LinkObjects.audit j.val [] (← IO.FS.readBinFile (dir / "historical")))
  return r.causes.length

def main : IO Unit := do
  let input ← IO.getStdin
  let mut links := 0
  let mut pulls := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let dir :: args := line.trim.splitOn " " | throw (IO.userError "missing snapshot")
    try
      pulls := pulls + (← inspect dir args)
    catch e => throw (IO.userError s!"{dir}: {e}")
    links := links + 1
  unless links > 0 do throw (IO.userError "empty discovery trace")
  IO.println s!"Verified {links} production archive reports and executables, {pulls} member pulls."
