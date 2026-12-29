import PeLinkClaim

/-! A linker for Windows programs and DLLs. It takes the arguments that compiler
drivers give to `ld`, `ld.lld` or `lld-link`, and acts as the one that it is
called by. -/
open CoreLink PeLink.Link

/-- The name that this program was started by. A link to it is not followed. -/
private def called : IO String := do
  try
    let b ← IO.FS.readBinFile "/proc/self/cmdline"
    return ((System.FilePath.mk (text b 0 b.size)).fileName.getD "")
  catch _ => return ((← IO.appPath).fileName.getD "")

private def run (name : String) (args : List String) : IO Unit := do
  let searches := ((← IO.getEnv "LIB").getD "").splitOn ";" |>.filter (!·.isEmpty)
  let (job,files) ← PeLink.Meaning.Call.link ⟨name,searches,args⟩
  for w in job.warnings do IO.eprintln s!"{name}: warning: {w}"
  for (path,b) in files do IO.FS.writeBinFile path b
  -- As a compiler driver would leave it.
  let all : IO.AccessRight := ⟨true,true,true⟩
  let others : IO.AccessRight := ⟨true,false,true⟩
  IO.setAccessRights job.output ⟨all,others,others⟩

def main (args : List String) : IO UInt32 := do
  let name ← called
  if PeLink.Meaning.Call.style ⟨name,[],[]⟩ == .gnu && args.any ["-v","--version","-V"].contains then
    IO.println "Lean reference linker for PE (compatible with GNU ld)"
    if args.length == 1 then return 0
  try run name args; return 0
  catch e => IO.eprintln s!"{name}: error: {e}"; return 1
