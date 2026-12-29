import MachoLinkMeaningFind
import CoreLinkCommand

/-! Check a finished image against what the claim about whole links asks of it:

    MachoLinkClaimMain a.out -arch arm64 -platform_version macos 13.0 13.0 main.o -lSystem -/
namespace MachoLink.Meaning
open CoreLink

def report (path : String) (args : List String) : IO Unit := do
  let o ← get (Options.parse (← Command.expand .llvm 16 args))
  let l ← get (Link.make (← Job.read o))
  let _ ← get (l.audit (fun x => .ok (l.find x)) (← IO.FS.readBinFile path))
  IO.println "right"

end MachoLink.Meaning

def main : List String → IO UInt32
  | out :: args => do
    try MachoLink.Meaning.report out args; return 0
    catch e => IO.eprintln s!"{out}: {e}"; return 1
  | [] => do IO.eprintln "usage: MachoLinkClaimMain IMAGE LINKER-ARGUMENTS..."; return 2
