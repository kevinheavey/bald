import LinkReferenceUnfold
import SystemLinkTlsScope

/-! Follow the thread-local accesses of a file from another linker and of our own link of the same
command, and the search for the names of each through its own libraries. -/
namespace LinkReference.Command
open SystemLink.Compare

/-- Our libraries come after `--with=`, and those of the other file after `--against=`. -/
def followBoth (path : String) (args : List String) : IO Unit := do
  let named := fun (key : String) => args.filterMap fun a => (a.dropPrefix? key).map (·.toString)
  let read := fun key => (named key).mapM fun (p : String) => IO.FS.readBinFile p
  let own ← read "--with="
  let others ← read "--against="
  let s ← interpret (args.filter fun a => !a.startsWith "--with=" && !a.startsWith "--against=")
  let (x,_) ← System.plan s.job.unfolded
  let one ← IO.ofExcept x.emit
  let two ← IO.FS.readBinFile path
  for (who,b,folds,libs) in [("our",one,none,own),("the other",two,s.job.folding,others)] do
    let a ← IO.ofExcept (run x b ⟨folds,false⟩)
    let t := a.accesses
    let (known,unknown) := t.count
    let calls := t.sections.foldl (fun n s => n+(s.found.filter (·.called.isSome)).size) 0
    let ⟨p,_,scope⟩ ← IO.ofExcept (SystemLink.Thread.follow x b libs)
    IO.println s!"In {who} file: {known} of {known+unknown} thread-local accesses, {calls} calls, \
      {p.imports.length} imports and {scope.libs.length} libraries."

end LinkReference.Command

def main (args : List String) : IO UInt32 := do
  try
    let path::rest := args | throw (IO.userError "usage: SystemLinkThreadMain FILE [--with=LIBRARY]... [--against=LIBRARY]... [LINKER ARGUMENT]...")
    LinkReference.Command.followBoth path rest
    return 0
  catch e =>
    IO.eprintln s!"link-reference: {e}"
    return 1
