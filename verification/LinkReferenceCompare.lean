import LinkReferenceCommand
import SystemLinkCompare

/-! Check a file from another linker against the plan for the same command.
The arguments are the file, then those of the linker. Nothing is written. -/
namespace LinkReference.Command
open SystemLink.Compare

def compare (path : String) (args : List String) : IO Unit := do
  let s ← interpret args
  let p ← s.job.prepare
  let .system x := p.image | throw (IO.userError "comparisons need an x86-64 file with a dynamic loader")
  let a ← IO.ofExcept (run x (← IO.FS.readBinFile path))
  let r := a.report
  IO.println s!"Compared {r.references.size} dynamic and {r.local_} local references in {r.sections.size} sections and {r.frames.size} frames."
  if r.thread != 0 then IO.println s!"Did not compare {r.thread} thread-local references."
  for m in r.missed do
    IO.println s!"Did not reach {x.plan.link.source.files[m.file]!.path}:({m.data.name})."

end LinkReference.Command

def main (args : List String) : IO UInt32 := do
  try
    let path::rest := args | throw (IO.userError "usage: LinkReferenceCompare FILE [LINKER ARGUMENT]...")
    LinkReference.Command.compare path rest
    return 0
  catch e =>
    IO.eprintln s!"link-reference: {e}"
    return 1
