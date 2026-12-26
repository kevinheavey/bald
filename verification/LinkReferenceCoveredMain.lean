import LinkReferenceSystemEquivalence
import LinkReferenceCovered

/-! Say whether the claim about whole links covers a command, and if not, why. The arguments are those of the linker.

Use `--driver NAME` for raw arguments as passed to NAME. The answers are about `Equivalence.AsksSystemFor`, or with `--freestanding` first, about `Equivalence.Asks` for a link that the freestanding stages can make. Its premises
have one value each, which the functions of the reference compute, so nothing is left to try, with one exception:
- `plugins`, `Flat` and all of `Comparable` except `Passed` are decided with a proof (`comparable_iff`).
- `Passed` says that a file of the command defines a name that is missing. This tries the files and members that the command has. A thin archive
  can have any contents in the statement, so one that is there counts as a reason if a name is missing at all.
- `Covers`, `System.beyond`, `unshared` and `takes` are the definitions themselves.
What a premise is about comes from the same calls as in the statement, but that this program makes all of them isn't proved. -/
namespace LinkReference.Equivalence
open LinkObjects Command CoreLink

/-- A selected file needs a name that no selected file defines. -/
private def openNames (i : LinkResolve.Input) : List Nat :=
  let chosen := LinkResolve.select i
  let defs := Std.HashSet.ofList (chosen.flatMap fun o => o.defs.map (·.key))
  (chosen.flatMap LinkResolve.Object.refs).filterMap fun r => if r.weak || defs.contains r.key then none else some r.key

/-- `Passed` with the members that the archives have. The statement also allows any contents of a thin archive. -/
private def passed (r : Request) (mode : ReadMode) (i : LinkResolve.Input) : List String := Id.run do
  let needs := openNames i
  if needs.isEmpty then return []
  let members := r.archives.flatMap fun a => (a.lazyMembers 0 mode).toOption.getD []
  for m in r.regular ++ members do
    if let .ok (j,_,_) := decodeWith [] [m] r.options mode then
      if j.archive.any fun x => needs.any (LinkResolve.provides · x) then return ["Passed"]
  if r.archives.any (· matches .thin ..) then ["Passed (any contents of a thin archive)"] else []

private def about (r : Request) (mode : ReadMode) : ResultOf (List String) := do
  let ms ← archiveGroup r.regular.length r.archives mode
  let (i,ps,_) ← decodeWith r.regular ms r.options mode
  return failing r ms i ps ++ passed r mode i

/-- The stages that take a link. -/
private def route (j : Command.Job) (p : Planned) : String :=
  match p.image with
  | .system _ => s!"system stages ({j.kind.describe})"
  | .static (.image (.regular _ .ordinary)) => "freestanding stages"
  | .static (.image (.regular _ .runtime)) => "freestanding stages with a runtime"
  | .static (.image _) => "freestanding stages with PHDRS, an overlay or another machine"
  | .static (.pic ..) | .static (.combined ..) => "freestanding stages with a GOT"
  | .static (.fixed _) => "freestanding stages with startup files"
  | .static (.object _) => "relocatable output"

def survey (older : Bool) (args : List String) : IO (String × List String) := do
  let (inv,args) := if older then (Invocation.gnu,args) else Invocation.checker args
  let words ← inv.expand args
  let s ← inv.interpret args
  let j := s.job
  let p ← if older then j.freestanding else j.prepare
  let (src,_) ← j.read
  let system := p.image matches .system _
  let bad := j.given.filter fun o => unshared.contains o
  let known := (if plugins words then [] else ["--plugin-opt"]) ++ bad.map ("unshared " ++ ·) ++
    if j.finish.icf.isSome then ["--icf"] else []
  if system then
    let (_,_,inputs) ← System.opened j
    let chosen ← System.program j
    return (route j p,known ++ (if inv.agrees args j then [] else ["wrong driver mode"]) ++
      (if SystemLink.Meaning.Covers chosen.options then [] else ["another machine or a script"]) ++
      (System.beyond inputs chosen).toList)
  if let .driver _ := inv then return (route j p,known ++ ["outside system stages"])
  let known := known ++ if Flat src.files then [] else ["nested groups"]
  let rest ← match p.image with
    | .static (.image (.regular r mode)) => do
      let d : Demand := ⟨mode,r,false,[]⟩
      let more ← Disk.lift (about r d.reading)
      pure ((if r.options.script.isSome then ["script"] else []) ++
        (if r.options.markers.isEmpty then [] else ["Asks.markers"]) ++ more)
    | _ => pure ["stages"]
  return (route j p,known ++ rest)

end LinkReference.Equivalence

def main (args : List String) : IO UInt32 := do
  let (older,args) := match args with
    | "--freestanding"::rest => (true,rest)
    | _ => (false,args)
  try
    let (route,reasons) ← LinkReference.Equivalence.survey older args
    IO.println s!"{if reasons.isEmpty then "covered" else "outside"}\t{route}\t{", ".intercalate reasons}"
    return 0
  catch e =>
    IO.println s!"error\t\t{e}"
    return 2
