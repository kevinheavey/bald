import LinkReferenceUnfold
import SystemLinkCompareThread
import SystemLinkComparePlain
import SystemLinkComparePart

/-! Check a file from another linker against the plan for the same command.
The arguments are the file, then those of the linker. Nothing is written.
`--each` checks several files against one plan, which takes most of the time. -/
namespace LinkReference.Command
open SystemLink.Compare

/-- Read a file, or only its loaded part and without section headers. -/
private def pull (path : String) (whole : Bool) : IO ByteArray := do
  if !whole then
    let size := (← System.FilePath.metadata path).byteSize.toNat
    let file ← IO.FS.Handle.mk path .read
    if let some n := reach (← file.read 65536) size then
      file.rewind
      let b ← file.read n.toUSize
      if b.size == n then return bare b
  IO.FS.readBinFile path

/-- Plan a command once. The result reads a file, compares it with the plan and describes the comparison. -/
def comparison (args : List String) : IO (String → IO (SystemLink.Result (List String))) := do
  -- Our own linker keeps the order of the command.
  let (shuffles,args) := args.partition fun a => a.startsWith "--shuffle-sections="
  let s ← interpret args
  -- The other linker can choose other sections to fold, so plan without.
  let (x,_) ← System.plan s.job.unfolded
  let whole := beyond x
  return fun path => do
    let b ← pull path whole
    let x := SystemLink.Compare.unloaded x b
    let result : SystemLink.Result (List String) := do
      if x.machine != .x86 then
        let a ← SystemLink.Plain.run x b
        return [s!"Compared {a.image.fields.size} references in {a.image.plan.atoms.size} sections."]
      let a ← run x b ⟨s.job.folding,!shuffles.isEmpty⟩
      let r := a.report
      let (known,others) := a.accesses.count
      return s!"Compared {r.references.size} dynamic and {r.local_} local references in {r.sections.size} sections and {r.frames.size} frames." ::
        (if known+others != 0 then [s!"Followed {known} of {known+others} thread-local accesses."] else []) ++
        r.missed.map fun m => s!"Did not reach {x.plan.link.source.files[m.file]!.path}:({m.data.name})."
    return result

/-- The exit status says whether the file is right (0) or wrong (1). It is 2 without an
answer, for example because of an option or relocation that is not supported. -/
def compare (path : String) (args : List String) : IO UInt32 := do
  let check ← comparison args
  match ← check path with
  | .ok lines =>
    for line in lines do IO.println line
    return 0
  | .error e =>
    IO.eprintln s!"link-reference: {e}"
    return if e.startsWith noRule then 2 else 1

/-- Print one line for each file: whether it agrees, and the description or the error. -/
def compareEach (paths args : List String) : IO Unit := do
  let check ← comparison args
  for path in paths do
    let (word,text) := match ← check path with
      | .ok lines => ("same"," ".intercalate lines)
      | .error e => ("refused",s!"link-reference: {e}")
    IO.println s!"{word} {text.replace "\n" " "}"

end LinkReference.Command

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | "--each"::rest =>
      let (paths,args) := rest.span (· != "--")
      LinkReference.Command.compareEach paths (args.drop 1)
      return 0
    | path::rest => LinkReference.Command.compare path rest
    | [] => throw (IO.userError "usage: LinkReferenceCompare FILE [LINKER ARGUMENT]...\n       LinkReferenceCompare --each FILE... -- [LINKER ARGUMENT]...")
  catch e =>
    IO.eprintln s!"link-reference: {e}"
    return 2
