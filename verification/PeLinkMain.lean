import PeLinkSystem

/-! A linker for Windows x64 programs. It takes the arguments that compiler
drivers give to `ld`, `ld.lld` or `lld-link`, and acts as the one that it is
called by. -/
open CoreLink PeLink.Link

/-- The name that this program was started by. A link to it is not followed. -/
private def called : IO String := do
  try
    let b ← IO.FS.readBinFile "/proc/self/cmdline"
    return ((System.FilePath.mk (text b 0 b.size)).fileName.getD "")
  catch _ => return ((← IO.appPath).fileName.getD "")

private def run (style : Style) (args : List String) : IO Unit := do
  let searches := match style, ← IO.getEnv "LIB" with
    | .microsoft, some dirs => (dirs.splitOn ";").filter (!·.isEmpty)
    | _, _ => []
  let (path,b) ← link style searches args
  IO.FS.writeBinFile path b

def main (args : List String) : IO UInt32 := do
  let name ← called
  let style := if name.toLower.startsWith "lld-link" || name.toLower.startsWith "link" then .microsoft else .gnu
  if style == .gnu && args.any ["-v","--version","-V"].contains then
    IO.println "Lean reference linker for PE (compatible with GNU ld)"
    if args.length == 1 then return 0
  try run style args; return 0
  catch e => IO.eprintln s!"{name}: error: {e}"; return 1
