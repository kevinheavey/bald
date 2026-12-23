import LinkReferenceCommand
import SystemLinkCompare

/-! Check a file from another linker against the plan for the same command.
The arguments are the file, then those of the linker. Nothing is written. -/
namespace LinkReference.Command
open SystemLink.Compare

def compare (path : String) (args : List String) : IO Unit := do
  -- Our own linker keeps the order of the command.
  let (shuffles,args) := args.partition fun a => a.startsWith "--shuffle-sections="
  let s ← interpret args
  if s.job.finish.icf.isSome && !s.job.finish.keepUnique.isEmpty then
    throw (IO.userError "comparisons are unsupported with --keep-unique")
  -- The other linker can choose other sections to fold, so plan without.
  let (x,_) ← System.plan {s.job with finish.icf := none}
  let a ← IO.ofExcept (run x (← IO.FS.readBinFile path) ⟨s.job.finish.icf,!shuffles.isEmpty⟩)
  let r := a.report
  IO.println s!"Compared {r.references.size} dynamic and {r.local_} local references in {r.sections.size} sections and {r.frames.size} frames."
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
