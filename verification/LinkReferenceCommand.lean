import LinkReferenceStaticLink
import LinkReferenceDynamicLink

/-! One link from its arguments to its output. The command runs this
in IO. In a Snapshot it is a function of the arguments and the files,
which is how LinkReferenceEquivalence talks about whole links. -/
namespace LinkReference.Command
open LinkObjects

/-- GNU ld's behavior where the older reference commands differ. -/
def defaults : State :=
  { job := {
      options := {flavor := some .gnu, archiveMode := .gnu}
      loading := {output := {relro := true}} } }

/-- A planned image, before its bytes exist. -/
inductive Image where
  | static (target : StaticLink.Target)
  | dynamic (target : LinkDelta.Dynamic.Target)

def Image.fresh : Image → ResultOf ByteArray
  | .static t => t.fresh
  | .dynamic t => t.fresh

/-- Start from an earlier image, if one is given. -/
def Image.write (prior : Option String) : Image → IO ByteArray
  | .static t => t.write prior
  | .dynamic t => LinkDelta.Dynamic.materialize prior t

theorem Image.write_none (x : Image) : x.write none = IO.ofExcept x.fresh := by
  cases x
  · exact StaticLink.Target.write_none _
  · rfl

/-- Run the stages up to placement. The result includes any warnings.
Fixed-address output is static for now: a shared library among its
inputs is refused while reading. -/
def Job.prepare [Disk m] (j : Job) : m (Image × List String) := do
  match j.kind with
  | .executable | .staticPie =>
    let p ← StaticLink.plan j
    return (.static (← Disk.lift p.target),p.warnings)
  | .pie | .shared => return (.dynamic (← DynamicLink.plan j).target,[])

def interpret [Disk m] (args : List String) : m State := do
  Disk.lift (parse defaults (← expandResponses 16 args) >>= State.finish)

/-- The complete link: read, select, collect, place, relocate, write. -/
def link [Disk m] (args : List String) : m ByteArray := do
  let (x,_) ← (← interpret args).job.prepare
  Disk.lift x.fresh

def warn (messages : List String) : IO Unit := do
  for w in messages.eraseDups do IO.eprintln s!"warning: {w}"

/-- Link one job in IO, updating an earlier image if one is named. -/
def Job.build (j : Job) (prior : Option String) : IO ByteArray := do
  let (x,warnings) ← j.prepare
  warn warnings
  x.write prior

end LinkReference.Command
