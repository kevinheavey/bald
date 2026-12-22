import LinkDeltaWorkspace
import LinkReferenceDynamicSelection

/-! ET_REL snapshots and references to the project's own previously
linked DSOs. Read each dependency anew at every edit, including a
repeat of the exact same command. -/
namespace LinkDelta.Dynamic
open LinkReference.Dynamic
set_option autoImplicit false

inductive Input where
  | object (file : ByteArray)
  | library (path : Nat) (asNeeded : Bool)

def readLibraryAt (files : Files) (path : Nat) : Except String ByteArray :=
  match files path with
  | some b => .ok b
  | none => .error "missing library"

def Input.read (files : Files) : Input → Except String (Bool × InputFile)
  | .object b => .ok (false,InputFile.raw b)
  | .library path asNeeded => do return (asNeeded,InputFile.raw (← readLibraryAt files path))

structure Request where
  dst : Nat
  soname : LinkReference.Name
  inputs : List Input
  runtime : List Nat := []
  order : Selection.Order := .lld
  version : Option LinkReference.Name := none
  interp : Option LinkReference.Name := none
  now : Bool := false
  runpath : Option LinkReference.Name := none
  script : VersionScript := {}
  binding : LocalBinding := .ordinary
  output : OutputOptions := {}

def Request.select (r : Request) (files : Files) : Except String Selection.Inputs := do
  let inputs ← r.inputs.mapM (Input.read files)
  let runtime ← r.runtime.mapM (readLibraryAt files)
  Selection.prepare r.order inputs (runtime.map InputFile.raw) r.version [] r.script

def Request.job (r : Request) (files : Files) : Except String Job := do
  let x ← r.select files
  let j ← prepareMany r.soname r.version r.interp x.objects x.direct x.runtime r.now r.runpath
    r.script r.binding r.output (scope := x.scope r.order)
  Selection.check x j.needed
  return j

def Request.edit (r : Request) : Edit :=
  ⟨r.dst,fun files => (r.job files).map Target.ordinary⟩

theorem Request.fresh_link (r : Request) (files : Files) :
    rebuild files r.edit = (r.job files).bind link := by
  simp only [rebuild,Request.edit,fresh]
  cases r.job files <;> rfl

theorem Request.repair_link {r : Request} {files : Files} {j : Job}
    (ok : r.job files = .ok j) :
    update files r.edit = repairTarget (old files r.edit) (.ordinary j) := by
  simp only [update,repair,Request.edit,ok]
  rfl

/-- In particular these jobs use the same multi-object selection,
frame preparation, link and audit functions as the ordinary CLI. -/
theorem requests (files : Files) (rs : List Request) :
    execute incremental files (rs.map Request.edit) =
      execute rebuild files (rs.map Request.edit) :=
  project ..

end LinkDelta.Dynamic
