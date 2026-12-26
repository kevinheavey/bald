import LinkReferenceArchiveReport
import CoreLinkCommand
import LinkReferenceStaticLink
import LinkReferenceReport
import LinkDeltaSystem
import LinkDeltaIO

/-! One link from its arguments to its output. The command runs this
in IO. In a Snapshot it is a function of the arguments and the files,
which is how LinkReferenceEquivalence talks about whole links. -/
namespace LinkReference.Command
open CoreLink (Disk Snapshot)
open LinkObjects

/-- A planned image, before its bytes exist. -/
inductive Image where
  | static (target : StaticLink.Target)
  | system (image : SystemLink.Image)

/-- `named` has the places of the files that the command names itself. The system stages check that their file means
what the command says. -/
def Image.fresh (named : List Nat) : Image → ResultOf ByteArray
  | .static t => t.fresh
  | .system x => SystemLink.Meaning.emit x named

/-- A link up to placement, with the plan of the last stage. -/
structure Planned where
  image : Image
  stage : LinkFinish.Stage := {}
  notes : Notes := {}

/-- Run the stages up to placement. A shared library among the inputs of a
static executable is refused while reading. -/
def Job.prepare [Disk m] (j : Job) : m Planned := do
  match j.kind with
  | .executable =>
    if ← System.takes j then return ← system
    let (target,stage,notes) ← StaticLink.prepare j
    return ⟨.static target,stage,notes⟩
  | .dynamic | .staticPie | .pie | .shared => system
where
  system := do
    let (x,stage,notes) ← System.plan j
    return ⟨.system x,stage,notes⟩

/-- The same with the freestanding stages wherever they can make the output. `LinkReferenceMain` uses them for its tests, and
the finished proofs about freestanding links are about them. -/
def Job.freestanding [Disk m] (j : Job) : m Planned := do
  match j.kind with
  | .executable =>
    if ← System.suits j then return ← prepare.system j
    let (target,stage,notes) ← StaticLink.prepare j
    return ⟨.static target,stage,notes⟩
  | .dynamic | .staticPie | .pie | .shared => prepare.system j

/-- The output of a plan. Only a `uuid` build ID uses the random bytes. -/
def Planned.build (p : Planned) (random : ByteArray) : ResultOf LinkFinish.Outcome :=
  p.image.fresh p.notes.named >>= p.stage.run random

/-- Start from an earlier image, if one is given. -/
def Planned.write (p : Planned) (random : ByteArray) : Option String → IO LinkFinish.Outcome
  | none => IO.ofExcept (p.build random)
  | some prior => match p.image with
    | .static t => t.repair prior (p.stage.run random)
    | .system x => StaticLink.repaired prior () LinkDelta.System.repair x fun b => do
      p.stage.run random (← SystemLink.Meaning.checked x p.notes.named b)

/-- None of these names is a file. -/
def absent [Disk m] : List String → m Unit
  | [] => pure ()
  | x::xs => do
    if ← Disk.present x then Disk.fail s!"-R {x}: reading only the symbols of a file is not supported"
    absent xs

def interpret [Disk m] (args : List String) : m State := do
  let s ← Disk.lift (parse defaults (← CoreLink.Command.expand .gnu 16 args) >>= State.finish)
  absent s.separate
  return s

/-- Read the names of --retain-symbols-file, separated by white space. Of this option and -s or -S, the last one counts. -/
def Job.retained [Disk m] (j : Job) : m Job := do
  if !j.given.contains "--retain-symbols-file" then return j
  if j.given.count "--retain-symbols-file" > 1 then Disk.fail "--retain-symbols-file is given twice"
  if j.last ["--retain-symbols-file","--strip-all","--strip-debug"] != some "--retain-symbols-file" then return j
  if j.finish.emitRelocs then Disk.fail "--retain-symbols-file is not supported with --emit-relocs, which needs the symbols"
  let b ← Disk.read (j.finish.retain.getD "")
  let words := (b.toList.splitOnP fun c => c == 32 || 9 ≤ c && c ≤ 13).filter (!·.isEmpty)
  return {j with finish := {j.finish with strip := .nothing, retained := some (.ofList (words.map fun w => ⟨w.toArray⟩))}}

/-- Stands for random bytes where a link has to be a function. -/
def fixedBytes : ByteArray := ⟨Array.replicate 16 0⟩

/-- The complete link: read, select, collect, place, relocate, write. -/
def link [Disk m] (args : List String) (random : ByteArray := fixedBytes) : m ByteArray := do
  let j ← (← interpret args).job.retained
  let p ← j.prepare
  return (← Disk.lift (p.build random)).file

/-- The same with the freestanding stages. -/
def linkFreestanding [Disk m] (args : List String) (random : ByteArray := fixedBytes) : m ByteArray := do
  let j ← (← interpret args).job.retained
  let p ← j.freestanding
  return (← Disk.lift (p.build random)).file

def warn (messages : List String) : IO Unit := do
  for w in messages.eraseDups do IO.eprintln s!"warning: {w}"

def Notes.print (x : Notes) : IO Unit := do
  warn x.warnings
  for line in x.remarks do IO.eprintln s!"link-reference: {line}"
  IO.print x.report

/-- A rule for make, with an empty one for each input as in GNU ld. -/
def rules (output : String) (inputs : List String) : String :=
  let quote := fun (s : String) => s.toList.foldl (init := "") fun t c =>
    t ++ if c == ' ' || c == '#' then s!"\\{c}" else if c == '$' then "$$" else String.singleton c
  let inputs := inputs.eraseDups.map quote
  s!"{quote output}:" ++ String.join (inputs.map (" \\\n  " ++ ·)) ++ "\n" ++
    String.join (inputs.map (s!"\n{·}:\n"))

/-- Publish what a link writes besides its output. A table of names goes behind the map. -/
def Job.report (j : Job) (p : Planned) (x : LinkFinish.Outcome) (names : String := "") : IO Unit := do
  if j.reports.archiveStats.isSome || j.reports.whyExtract.isSome then
    match p.image with
    | .system image => ArchiveReport.publish j image.plan.link.source
    | .static _ => throw (IO.userError "archive reports require the system link stages")
  p.notes.print
  match j.finish.map,x.map with
  | some "-",some text => IO.print (text ++ names)
  | some path,some text => IO.FS.writeFile path (text ++ names)
  | _,_ => pure ()
  if let some path := j.dependencies then IO.FS.writeFile path (rules j.output p.notes.files)

/-- Link one job in IO, updating an earlier image if one is named. -/
def Job.build (j : Job) (prior : Option String) : IO ByteArray := do
  let s ← System.survey j
  s.print (j.options.flavor == some .lld)
  if j.finish.map.isNone then IO.print s.cross
  let j ← j.retained
  let p ← j.prepare
  let x ← p.write (← IO.getRandomBytes 16) prior
  j.report p x s.cross
  return x.file

end LinkReference.Command
