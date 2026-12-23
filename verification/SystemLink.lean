import SystemLinkAudit
import SystemLinkEdit
import SystemLinkPowerSave
import SystemLinkAdjust
import SystemLinkLazy

/-! The whole link of already opened inputs. -/
namespace SystemLink

private def edit (o : Options) (l : Linkage) (a : Atom) : Result Atom := do
  let file := l.source.files[a.file]!
  let plan : Plan := {options := o, link := l, atoms := #[]}
  let target := fun i =>
    let k := l.key a.file i
    let near := match l.place k with
      | .inside .. | .layout true => true
      | _ => false
    let entry := plan.dynamic k || plan.indirect k
    let arm : Arm.Target := ⟨if entry then some false else match l.definition k with
      | some (_,s) => if s.kind == 2 then some (s.value%2 == 1) else none
      | none => none,entry⟩
    ({name := file.symbols[i]!.name, near, leaves := plan.dynamic k || Thunk.forgets file.symbols[i]!.other, arm} : Edit.Target)
  let data ← (Edit.run o.machine o.alone (o.kind == .shared) o.kind.pic a.data target).mapError fun e => s!"{file.path}: {e}"
  return {a with data}

/-- Names that the command itself refers to. -/
def roots (o : Options) : List String :=
  (if o.kind == .shared then o.entry.toList.filter fun _ => o.needsEntry else [o.entry.getD "_start"]) ++ o.undefined ++
    o.definitions.filterMap (·.target)

/-- Choose the files and definitions of the link, and the PROVIDE
assignments of a script that it uses. -/
def resolve (o : Options) (inputs : List Input) : Result (Resolved × Option Scripted.Source) :=
  let q : Request := {
    machine := o.machine, roots := roots o, source := o.script, defined := o.definitions.map (·.name), multiple := o.multiple}
  if o.lazy then Lazy.run q inputs else Resolved.run q inputs

def select (o : Options) (inputs : List Input) : Result Resolved := (·.1) <$> resolve o inputs

/-- What a script does to sections before anything has an address. It can
discard them, keep them from section collection or drop their contents. -/
private structure Fate where
  options : Options
  link : Linkage
  table : Option Scripted.Table := none

private def Fate.make (o : Options) (l : Linkage) : Fate := Id.run do
  let some s := o.script | return ⟨o,l,none⟩
  let mut r := l.source
  let table := Scripted.tableOf s r.files [propertyName,".note.gnu.build-id",".eh_frame_hdr"]
  let gone := table.discards table.linker
  for f in [:r.files.size] do
    let mut out := r.dropped[f]!
    for c in r.files[f]!.sections do
      let (file,name) := Scripted.nameOf r.files f c
      if table.discards file name || (o.orphans == .discard && c.alloc && (table.slots file name).isEmpty) then
        out := out.insert c.index
    r := {r with dropped := r.dropped.set! f out}
  let forced := if gone propertyName then 0 else o.forced
  if gone propertyName then r := {r with files := r.files.map fun f => {f with features := 0, markers := []}}
  let o := {o with forced, buildId := if gone ".note.gnu.build-id" then none else o.buildId, frameHeader := o.frameHeader && !gone ".eh_frame_hdr"}
  return ⟨o,{l with source := r},table⟩

/-- Fit a section to its output. Old constructor tables turn around in an
array, and NOLOAD memory has no contents. -/
private def Fate.adapt (x : Fate) (a : Atom) : Result Atom := do
  let c := a.data
  let files := x.link.source.files
  let (output,storage) := match x.table with
    | none => (outputName c.name,Scripted.Storage.ordinary)
    | some t =>
      let (file,name) := Scripted.nameOf files a.file c
      (t.destination file name,((t.slots file name).head?.map fun s => (t.output s).storage).getD .ordinary)
  if storage == .reserved && !c.zero && c.size != 0 then
    require (c.relocs.isEmpty && c.data.data.all (· == 0))
      s!"{files[a.file]!.path}: section {c.name} has contents, but {output} is a NOLOAD section"
    return {a with data := {c with kind := 8, data := .empty}}
  if backwards c && [".init_array",".fini_array"].contains output then return {a with data := reversed c x.options.machine.word}
  return a

def prepare (o : Options) (inputs : List Input) : Result Image := do
  let inputs := if o.machine == .power then inputs ++ [PowerSave.library] else inputs
  let (r,script) ← resolve o inputs
  let o := {o with script}
  let r ← r.adjust o
  if !o.loose.getD (o.kind == .shared) then r.complete o.ignored
  if o.alone then
    if let some lib := r.libraries[0]? then throw s!"{lib.path}: shared library in a static link"
  let r ← r.localize o
  let fate := Fate.make o (Thunk.add o (Linkage.make r))
  let (o,l) := (fate.options,fate.link)
  let read := (script.map fun s => s.expressions.flatMap Scripted.references).getD []
  let index := fun (name : String) => r.index[name]?
  let roots := (roots o ++ [o.init,o.fini] ++ read).filterMap index
  let pinned := fun (file : Nat) (c : Contribution) => fate.table.any fun t =>
    let (file,name) := Scripted.nameOf l.source.files file c
    t.keeps file name
  let atoms ← (← Live.select l o.gc o.lazy (roots ++ exported o l) pinned).mapM fate.adapt
  let atoms ← atoms.mapM (edit o l)
  let x ← Image.build (← Plan.scan o l atoms)
  if o.orphans == .refuse then
    if let some m := x.orphans[0]? then throw m
  return x

/-- Only bytes that pass the audit leave the linker. -/
def Image.emit (x : Image) : Result ByteArray := do
  let b ← x.write
  let _ ← x.audit b
  return b

end SystemLink
