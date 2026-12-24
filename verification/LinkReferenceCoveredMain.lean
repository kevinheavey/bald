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

/-- The conditions about the selected program that fail. `Passed` is left out: it needs a search of all archives. -/
private def about (r : Request) (mode : ReadMode) : ResultOf (List String) := do
  let ms ← archiveGroup r.regular.length r.archives mode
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
    some_ (defs.any fun x => x.weak && defs.any fun y => y.key == x.key && y.common.isSome &&
      defs.any fun z => z.key == x.key && !z.weak && z.common.isNone) "Overtaken" ++
    some_ (defs.any (assigned.contains ·.key) || !(r.options.definitions.map (·.name.bytes)).Nodup) "Unassigned"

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
