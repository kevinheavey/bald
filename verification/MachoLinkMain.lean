import CoreLinkCommand
import MachoLinkAudit

/-! A Mach-O linker for arm64 and x86-64, which takes the arguments that Clang and
rustc pass to Apple's `ld` or to `ld64.lld`. -/
open CoreLink MachoLink

private def run (args : List String) : IO Unit := do
  if args == ["-v"] || args == ["--version"] then
    IO.println "Lean Mach-O linker (compatible with Apple's ld)"
    return ()
  let o ← get (Options.parse (← Command.expand .llvm 16 args))
  let j ← Job.read o
  let b ← get (do Output.link (← Write.arrange (← Plan.make j)))
  -- A new file, since the kernel may still know the signature of an old one.
  let part := s!"{o.output}.part"
  IO.FS.writeBinFile part b
  IO.setAccessRights part ⟨⟨true,true,true⟩,⟨true,false,true⟩,⟨true,false,true⟩⟩
  IO.FS.rename part o.output

def main (args : List String) : IO UInt32 := do
  try run args; return 0
  catch e => IO.eprintln s!"ld64.lean: error: {e}"; return 1
