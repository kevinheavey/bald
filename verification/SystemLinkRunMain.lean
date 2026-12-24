import LinkReferenceUnfold
import SystemLinkBoth
import SystemLinkDescriptorStub
import SystemLinkOperands
import SystemLinkPltFrames
import SystemLinkPrograms
import SystemLinkTlsProvider

/-! Run a freestanding program from another linker beside our own link of the same command,
and expect the same calls, loads, stores and exit status. Each has its own libraries. -/
namespace LinkReference.Command
open SystemLink.Compare

private def libraries (paths : List String) : IO (List Relr.Dynamic.Source) := do
  let files ← paths.mapM fun (p : String) => return Dynamic.InputFile.mk (← IO.FS.readBinFile p) (some (Dynamic.ascii p))
  return Dynamic.InputFile.place files []

/-- Our libraries come after `--with=`, and those of the other program after `--against=`.
With `--leaf`, all calls are to functions that call nothing, and are compared as a whole. Without
`--max-steps=`, the limit on instructions grows for as long as nothing else is wrong. -/
def runBoth (status : Nat) (path : String) (args : List String) : IO Unit := do
  let named := fun (key : String) => args.filterMap fun a => (a.dropPrefix? key).map fun (r : String.Slice) => r.toString
  let own := named "--with="
  let other := named "--against="
  let leaf := args.contains "--leaf"
  let limit ← (named "--max-steps=").head?.mapM fun (s : String) => match s.toNat? with
    | some n => pure n
    | none => throw (IO.userError "expected an instruction limit")
  let s ← interpret (args.filter fun a => a != "--leaf" && !["--with=","--against=","--max-steps="].any (a.startsWith ·))
  let (x,_) ← System.plan s.job.unfolded
  let one ← IO.ofExcept x.emit
  let two ← IO.FS.readBinFile path
  let files ← libraries own
  let others ← libraries other
  if leaf then
    let r ← IO.ofExcept (sameCalls x one two files others ⟨s.job.folding,false⟩ status)
    IO.println s!"Both called {r.twin.trace.length} leaf functions and stopped with status {status}."
    return
  for attempt in [:if limit.isSome then 1 else 12] do
    match sameRun x one two files others ⟨s.job.folding,false⟩ status (limit.getD (Dynamic.Compare.Chain.budget attempt)) with
    | .ok r =>
      IO.println s!"Both made {(r.twin.trace.filter Dynamic.Compare.Chain.Event.called).length} calls and stopped with status {status}."
      return
    | .error e => if e != Dynamic.Compare.Chain.exhausted then throw (IO.userError e)
  throw (IO.userError Dynamic.Compare.Chain.exhausted)

/-- Link and check what a loader reads as the names and versions of the result. -/
def checkNames (args : List String) : IO Unit := do
  let (x,_) ← System.plan (← interpret args).job.unfolded
  let r ← IO.ofExcept (SystemLink.named x (← IO.ofExcept x.emit))
  let _ ← IO.ofExcept (SystemLink.directory x r.obj)
  IO.println s!"Checked {r.obj.symbols.length-1} dynamic symbols and {r.obj.vers.definitions.length} versions."

/-- Link a shared object and look up its names in the program after `--host=`. -/
def openIn (args : List String) : IO Unit := do
  let named := fun (key : String) => args.filterMap fun a => (a.dropPrefix? key).map fun (r : String.Slice) => r.toString
  let (x,_) ← System.plan (← interpret (args.filter fun a => !a.startsWith "--with=" && !a.startsWith "--host=" && a != "--indirect")).job.unfolded
  let host ← (named "--host=").head?.mapM fun (p : String) => IO.FS.readBinFile p
  let b ← IO.ofExcept x.emit
  let files ← libraries (named "--with=")
  let open_ := x.open_.rows.filter fun q => x.open_.required q.2
  if args.contains "--indirect" then
    let _ ← IO.ofExcept (SystemLink.openedIndirect x b (2^44) files host)
  else
    let _ ← IO.ofExcept (SystemLink.opened x b (2^44) files host)
  IO.println s!"{if host.isNone then "Left" else "Found"} {open_.length} names in the host."

/-- Link, run the resolvers of the result and its libraries, and print each site with its
resolver, the result and the word in memory at the end. A first call at a site can follow, or several without a cache. A shared
object can be opened by the program after `--host=`. -/
def resolveAll (fuel : Nat) (args : List String) : IO Unit := do
  let own := fun (a : String) => a.startsWith "--with=" || a.startsWith "--host=" || a.startsWith "--call=" || a == "--uncached" || a == "--libc"
  let named := fun (key : String) => args.filterMap fun a => (a.dropPrefix? key).map fun (r : String.Slice) => r.toString
  let (x,_) ← System.plan (← interpret (args.filter (!own ·))).job.unfolded
  let sites ← (named "--call=").mapM fun (s : String) => match s.toNat? with
    | some n => pure n
    | none => throw (IO.userError "expected an address")
  let b ← IO.ofExcept x.emit
  let files ← libraries (named "--with=")
  let cache := !args.contains "--uncached"
  let print {main ctx root bias} (r : SystemLink.Ran x b bias files main ctx root fuel sites cache) : IO Unit := do
    let stored := Relr.Elf.peek 8 r.report.demands.last.mem
    for a in r.report.startup.answers do IO.println s!"eager {a.job.site} {a.job.pc} {a.result} {stored a.job.site}"
    for d in r.report.demands.log do IO.println s!"{if d.hit then "cached" else "lazy"} {d.site} {d.pc} {d.target} {stored d.site}"
  match (named "--host=").head? with
  | some h =>
    let ⟨_,o⟩ ← IO.ofExcept (SystemLink.openedIndirect x b (2^44) files (some (← IO.FS.readBinFile h)))
    print (← IO.ofExcept (o.ran fuel sites cache))
  | none =>
    let ⟨_,r⟩ ← IO.ofExcept (SystemLink.ran x b 0 files (args.contains "--libc") fuel sites cache)
    print r

/-- Link a program and check its copies of library variables. -/
def checkCopies (args : List String) : IO Unit := do
  let own := fun (a : String) => a.startsWith "--with=" || a == "--libc"
  let (x,_) ← System.plan (← interpret (args.filter (!own ·))).job.unfolded
  let _ ← IO.ofExcept (SystemLink.withCopies x (← IO.ofExcept x.emit) (← libraries (args.filterMap fun a => (a.dropPrefix? "--with=").map (·.toString))) (args.contains "--libc"))
  IO.println s!"Checked {x.plan.copies.size} copies."

/-- Compare a file with our link of the same command, both loaded with the libraries after `--with=`. -/
def loadBoth (path : String) (args : List String) : IO Unit := do
  let s ← interpret (args.filter fun a => !a.startsWith "--with=")
  let (x,_) ← System.plan s.job.unfolded
  let files ← libraries (args.filterMap fun a => (a.dropPrefix? "--with=").map (·.toString))
  let r ← IO.ofExcept (sameLoads x (← IO.ofExcept x.emit) (← IO.FS.readBinFile path) files ⟨s.job.folding,false⟩)
  IO.println s!"Both ask {r.files.length} libraries for the same definitions."

/-- Compare a program with our link of the same command: the library definitions that they find, their
copies of variables, their startup functions and, with a limit, the resolvers that they run. -/
def checkBoth (path : String) (args : List String) : IO Unit := do
  let own := fun (a : String) => a.startsWith "--with=" || a == "--libc" || a.startsWith "--resolvers="
  let named := fun (key : String) => args.filterMap fun a => (a.dropPrefix? key).map fun (r : String.Slice) => r.toString
  let s ← interpret (args.filter (!own ·))
  let (x,_) ← System.plan s.job.unfolded
  let p ← IO.ofExcept (both x (← IO.ofExcept x.emit) (← IO.FS.readBinFile path) ⟨s.job.folding,false⟩ (← libraries (named "--with=")) (args.contains "--libc"))
  let _ ← IO.ofExcept (sameStart p.first p.second)
  let n := (SystemLink.arrays.map fun a => (((x.functions a.1).toOption).getD []).length).sum
  let copies := (p.left.group.batches.flatten.filter isCopy).length
  let ran ← match (named "--resolvers=").head? with
    | none => pure 0
    | some f =>
      let some fuel := f.toNat? | throw (IO.userError "expected a number of instructions")
      let r ← IO.ofExcept (sameResolvers p fuel)
      pure (SystemLink.Compare.ran r.left).length
  IO.println s!"Both find the same definitions, with {copies} copies, {n} startup and exit functions and {ran} resolvers."

/-- Check that the records for the PLT in a file of another linker lead an unwinder to the caller. -/
def checkPlt (path : String) (args : List String) : IO Unit := do
  let s ← interpret args
  let (x,_) ← System.plan s.job.unfolded
  let a ← IO.ofExcept (run x (← IO.FS.readBinFile path) ⟨s.job.folding,false⟩)
  let ⟨v,_⟩ ← IO.ofExcept (SystemLink.Unwinding.sight (SystemLink.Atoms.of x) a)
  let frames ← IO.ofExcept (SystemLink.Unwinding.pltFrames v)
  let late := frames.countP fun f => f.2.1 matches .late _
  let stub ← IO.ofExcept (SystemLink.Unwinding.descriptorStub v)
  IO.println s!"Checked {frames.length} records for the PLT, {late} of them for late binding.{if stub.isSome then " TLS descriptors bind late too." else ""}"

/-- Check the instructions in a file of another linker that take an address from the GOT. -/
def checkOperands (path : String) (args : List String) : IO Unit := do
  let s ← interpret args
  let (x,_) ← System.plan s.job.unfolded
  let a ← IO.ofExcept (run x (← IO.FS.readBinFile path) ⟨s.job.folding,false⟩)
  let ⟨v,_⟩ ← IO.ofExcept (SystemLink.Unwinding.sight (SystemLink.Atoms.of x) a)
  let all ← IO.ofExcept (SystemLink.Operands.all v)
  IO.println s!"Checked {all.countP fun o => o.2.2.2.isKept} loads from the GOT and {all.countP fun o => o.2.2.2.isDirect} that no longer need it, of {all.length}."

/-- Compare the thread-local variables that a shared object exports with those of our link of the same command. -/
def checkSupply (path : String) (args : List String) : IO Unit := do
  let s ← interpret args
  let (x,_) ← System.plan s.job.unfolded
  let _ ← IO.ofExcept (sameSupply x (← IO.ofExcept x.emit) (← IO.FS.readBinFile path) ⟨s.job.folding,false⟩)
  IO.println s!"Both supply the same {(threadExports x).length} thread-local variables."

/-- Compare a program with our link of the same command, where each has its own files of the same libraries. -/
def checkPrograms (path : String) (args : List String) : IO Unit := do
  let named := fun (key : String) => args.filterMap fun a => (a.dropPrefix? key).map fun (r : String.Slice) => r.toString
  let s ← interpret (args.filter fun a => !["--with=","--against="].any (a.startsWith ·))
  let (x,_) ← System.plan s.job.unfolded
  let p ← IO.ofExcept (SystemLink.Compare.programs x (← IO.ofExcept x.emit) (← IO.FS.readBinFile path) ⟨s.job.folding,false⟩
    (← (named "--with=").mapM fun (f : String) => IO.FS.readBinFile f) (← (named "--against=").mapM fun (f : String) => IO.FS.readBinFile f))
  let _ ← IO.ofExcept p.routines
  IO.println s!"Both load {p.left.libs.length} libraries and find the same {p.left.imports.length} definitions, with {p.left.copies.length} copies."

end LinkReference.Command

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | "names"::rest => LinkReference.Command.checkNames rest; return 0
    | "opens"::rest => LinkReference.Command.openIn rest; return 0
    | "resolves"::fuel::rest =>
      let some n := fuel.toNat? | throw (IO.userError "expected a number of instructions")
      LinkReference.Command.resolveAll n rest; return 0
    | "copies"::rest => LinkReference.Command.checkCopies rest; return 0
    | "both"::path::rest => LinkReference.Command.checkBoth path rest; return 0
    | "plt"::path::rest => LinkReference.Command.checkPlt path rest; return 0
    | "operands"::path::rest => LinkReference.Command.checkOperands path rest; return 0
    | "supply"::path::rest => LinkReference.Command.checkSupply path rest; return 0
    | "programs"::path::rest => LinkReference.Command.checkPrograms path rest; return 0
    | "loads"::path::rest => LinkReference.Command.loadBoth path rest; return 0
    | _ => pure ()
    let status::path::rest := args | throw (IO.userError "usage: SystemLinkRunMain STATUS FILE [--with=LIBRARY]... [--against=LIBRARY]... [--leaf] [--max-steps=N] [LINKER ARGUMENT]..., SystemLinkRunMain names LINKER ARGUMENT..., SystemLinkRunMain supply FILE LINKER ARGUMENT..., SystemLinkRunMain programs FILE [--with=LIBRARY]... [--against=LIBRARY]... LINKER ARGUMENT..., SystemLinkRunMain plt FILE LINKER ARGUMENT..., SystemLinkRunMain operands FILE LINKER ARGUMENT..., SystemLinkRunMain both FILE [--with=LIBRARY]... [--libc] [--resolvers=LIMIT] LINKER ARGUMENT..., SystemLinkRunMain copies [--with=LIBRARY]... [--libc] LINKER ARGUMENT..., SystemLinkRunMain resolves LIMIT [--host=FILE] [--with=LIBRARY]... [--call=SITE]... [--uncached] [--libc] LINKER ARGUMENT..., SystemLinkRunMain opens [--indirect] [--host=FILE] [--with=LIBRARY]... LINKER ARGUMENT... or SystemLinkRunMain loads FILE [--with=LIBRARY]... LINKER ARGUMENT...")
    let some status := status.toNat? | throw (IO.userError "expected an exit status")
    unless status < 256 do throw (IO.userError "exit status must fit in one byte")
    LinkReference.Command.runBoth status path rest
    return 0
  catch e =>
    IO.eprintln s!"link-reference: {e}"
    return 1
