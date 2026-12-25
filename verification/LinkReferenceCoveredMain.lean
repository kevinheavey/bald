import LinkReferenceSystemEquivalence

/-! Say whether the claim about whole links covers a command, and if not, why.
The arguments are those of the linker. This evaluates the conditions of
`Equivalence.Asks`, or of `Equivalence.AsksSystem` for a link that takes the system stages, one by one, so that a survey of real links can count the
reasons. It is a tool for tests: nothing is proved about its answers. -/
namespace LinkReference.Equivalence
open LinkObjects Command CoreLink
open Relr.Elf (number)

private def flat (xs : List ScriptSource.Argument) : Bool :=
  xs.all fun | .group ys => ys.all fun | .group _ => false | _ => true
             | _ => true

/-- The sections that `Contributes` describes. -/
private def contributions (files : Array ByteArray) (i : LinkResolve.Input) : List Contribution :=
  ((LinkResolve.select i).filterMap LinkResolve.Object.fileSlot).flatMap fun k => (do
    let b ← files[k]?
    let f ← (Relr.Elf.Objects.readInfoAs 8 1 b).toOption
    let t ← f.sections[Relr.Elf.Objects.sectionNames b]?
    return f.sections.toList.filterMap fun (h : Relr.Elf.Objects.Section) => do
      guard (h.flags &&& 2 != 0)
      let row := number b 40 8 + 64*h.index
      return (⟨h,← (Relr.Elf.Objects.nameAt b t (number b row 4)).toOption,number b (row+48) 8⟩ : Contribution)).getD []

/-- The parts of `Separate` that fail. -/
private def mixed (gc : Bool) (cs : List Contribution) : List String :=
  let pairs := fun (p : Contribution → Contribution → Bool) => cs.any fun x => cs.any fun y => x.output == y.output && p x y
  let isInit := fun (x : Contribution) => [".init",".fini"].any fun n => x.name == LinkReserved.ascii n
  (if pairs fun x y => x.access &&& 1 != 0 && y.access &&& 4 != 0 then ["access"] else []) ++
  (if pairs fun x y => x.header.flags &&& 0x400 != y.header.flags &&& 0x400 then ["threads"] else []) ++
  (if cs.any fun x => x.header.flags &&& 0x400 != 0 && [".bss",".lbss"].any fun n => x.output == LinkReserved.ascii n then ["commons"] else []) ++
  (if pairs fun x y => (x.header.size == 0 || gc) && y.header.size != 0 && x.access &&& y.access != x.access then ["spare"] else []) ++
  (if cs.any fun x => isInit x && x.header.size != 0 && !(startup x.name x.header.flags && x.header.kind != 8) then ["routines"] else []) ++
  (if cs.any fun x => x.name == LinkReserved.ascii ".sframe" || (LinkReserved.ascii ".eh_frame.").isPrefixOf x.name then ["traces"] else []) ++
  if cs.any fun x => (LinkArrays.family x.name).isSome && x.header.size != 0 && x.align != 8 then ["arrays"] else []

/-- A selected file needs a name that no selected file defines. -/
private def openNames (i : LinkResolve.Input) : List Nat :=
  let chosen := LinkResolve.select i
  let defs := Std.HashSet.ofList (chosen.flatMap fun o => o.defs.map (·.key))
  (chosen.flatMap LinkResolve.Object.refs).filterMap fun r => if r.weak || defs.contains r.key then none else some r.key

/-- `Passed` with the members that the archives have. The statement also allows any contents of a thin archive. -/
private def passed (r : Request) (i : LinkResolve.Input) : List String := Id.run do
  let needs := openNames i
  if needs.isEmpty then return []
  let mut out := []
  if r.archives.any fun | .thin .. => true | _ => false then out := ["Passed (any contents of a thin archive)"]
  for rm in [ReadMode.reference,.runtime] do
    let mut files := r.regular
    for a in r.archives do
      match a.lazyMembers 0 rm with
      | .ok ms => files := files ++ ms
      | .error _ => pure ()
    for m in files do
      match decodeWith [] [m] r.options rm with
      | .ok (j,_,_) => if j.archive.any fun x => needs.any (LinkResolve.provides · x) then return "Passed"::out
      | .error _ => pure ()
  return out

/-- The conditions about the selected program that fail for these members in this mode. -/
private def failing (r : Request) (ms : List ByteArray) (mode : ReadMode) : ResultOf (List String) := do
  let (i,ps,_) ← decodeWith r.regular ms r.options mode
  let chosen := LinkResolve.select i
  let index := LinkResolve.winners i
  let refs := chosen.flatMap LinkResolve.Object.refs
  let defs := chosen.flatMap LinkResolve.Object.defs
  let records := Std.HashSet.ofList ((ps.filter (·.block.unwind)).map (·.block.id))
  let assigned := ["_edata","__bss_start","_end"].map (key ∘ LinkReserved.ascii)
  let some_ := fun (b : Bool) (s : String) => if b then [s] else []
  return some_ (refs.any (·.key == etext)) "__etext" ++
    (mixed r.gc (contributions (r.regular ++ ms).toArray i)).map ("Separate." ++ ·) ++
    some_ (ps.any fun p => !p.block.unwind && p.block.sites.any fun a =>
      (a.key.bind index.find).any fun t => records.contains t.sectionId) "Unread" ++
    some_ ((SectionBounds.requests r.options i ps).any fun e => ps.any fun p => e.ids.contains p.block.id && p.flags &&& 16 != 0) "Unpooled" ++
    passed r i ++
    some_ (defs.any fun x => x.weak && defs.any fun y => y.key == x.key && y.common.isSome &&
      defs.any fun z => z.key == x.key && !z.weak && z.common.isNone) "Overtaken" ++
    some_ (defs.any (assigned.contains ·.key) || !(r.options.definitions.map (·.name.bytes)).Nodup) "Unassigned"

/-- The statement asks for the conditions with every list of members and in every mode. This tries the real ones, and then no members and the other modes. -/
private def about (r : Request) (mode : ReadMode) : ResultOf (List String) := do
  let ms ← archiveGroup r.regular.length r.archives mode
  let real ← failing r ms mode
  let mut out := real
  for (name,ms',rm) in [("no members",[],mode),("reference mode",ms,.reference),("runtime mode",ms,.runtime),("certificate mode",ms,.certificate),("PIC mode",ms,.pic),
      ("PIC runtime mode",ms,.picRuntime)] do
    if rm != mode || name == "no members" && !ms.isEmpty then
      match failing r ms' rm with
      | .ok more => out := out ++ (more.filter (!real.contains ·)).map (s!"{name}: " ++ ·)
      | .error _ => pure ()
  return out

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

def survey (args : List String) : IO (String × List String) := do
  let words ← CoreLink.Command.expand .gnu 16 args
  let s ← interpret args
  let j := s.job
  let p ← j.prepare
  let (src,_) ← j.read
  let system := p.image matches .system _
  let bad := j.given.filter fun o => unshared.contains o
  let known := if words.any fun w => w.startsWith "-O" && (w.drop 2).toString.toNat?.isNone then ["levels"] else []
  let strange := words.any fun w => (w.startsWith "-plugin-opt" || w.startsWith "--plugin-opt") &&
    !(w.startsWith "-plugin-opt=-" || w.startsWith "-plugin-opt=/")
  let known := known ++ (if strange then ["--plugin-opt"] else []) ++ bad.map ("unshared " ++ ·) ++ if j.finish.icf.isSome then ["--icf"] else []
  if system then
    let (_,_,inputs) ← System.opened j
    let chosen ← System.program j
    return (route j p,known ++ (if j.options.flavor == some .lld then ["LLD mode"] else []) ++
      (if SystemLink.Meaning.Covers chosen.options then [] else ["another machine or a script"]) ++
      (System.beyond inputs chosen).toList)
  let known := known ++
    (if j.finish.wrap.isEmpty then [] else ["--wrap"]) ++ if flat src.files then [] else ["nested groups"]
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
  try
    let (route,reasons) ← LinkReference.Equivalence.survey args
    IO.println s!"{if reasons.isEmpty then "covered" else "outside"}\t{route}\t{", ".intercalate reasons}"
    return 0
  catch e =>
    IO.println s!"error\t\t{e}"
    return 2
