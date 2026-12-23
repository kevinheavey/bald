import MachoLinkLive

/-! Decide what the linker has to make itself: cells that hold addresses,
stubs that jump through them, and requests for names from other images. -/
namespace MachoLink
open CoreLink
open Std

/-- A list without repeats, and the position of each member. -/
structure Numbered (α : Type) [BEq α] [Hashable α] where
  all : Array α := #[]
  index : HashMap α Nat := {}
  deriving Inhabited

def Numbered.add [BEq α] [Hashable α] (n : Numbered α) (a : α) : Numbered α :=
  if n.index.contains a then n else ⟨n.all.push a,n.index.insert a n.all.size⟩

structure Plan where
  job : Job
  pieces : Pieces
  live : Array Bool
  /-- Cells of `__got`, stubs, and cells of `__thread_ptrs`. -/
  slots : Numbered Referent := {}
  stubs : Numbered Referent := {}
  threads : Numbered Referent := {}
  /-- Names that dyld has to find in other images. -/
  imports : Numbered String := {}
  /-- Names that some file cannot do without. -/
  strict : HashSet String := {}
  /-- The libraries to load, as positions in `job.linked`. -/
  loaded : Numbered Nat := {}
  deriving Inhabited

namespace Job

/-- An address in this image that dyld cannot replace. -/
def settled (j : Job) (r : Referent) : Bool :=
  let own := match j.resolved.home r with
    | .inside .. | .common _ | .header => true
    | _ => false
  own && match r with
    | .global name => !j.shared name
    | .own .. => true

/-- What one fixup asks the linker to make. -/
structure Wants where
  slot : Bool := false
  stub : Bool := false
  thread : Bool := false
  deriving Repr, Inhabited

/-- A load of an address that is settled can compute it instead. That is
only possible for `ldr` or `movq` of a 64-bit register without an addend. -/
def wants (j : Job) (p : Piece) (q : Fixup) (r : Referent) : Wants :=
  let settled := j.settled r
  let outside := j.resolved.home r matches .outside _
  let shared := match r with | .global name => j.shared name | _ => false
  -- An x86-64 field holds its addend. `movq` can become `leaq`.
  let direct := settled && j.arch == .x64 && (Reloc.loadToLea p.data q.offset).isOk &&
    ((field p.data q.offset q.kind.width).toOption.getD 0 : Int)+q.addend == 0
  match j.arch, q.kind.code with
  | _, 2 => { stub := outside || shared }
  | .x64, 3 => { slot := !direct }
  | .x64, 4 => { slot := true }
  | .x64, 9 => { thread := !direct }
  | .x64, _ => {}
  | _, 5 => { slot := !settled || q.addend != 0 }
  | _, 6 =>
    let word := (field p.data q.offset 4).toOption.getD 0
    { slot := !settled || q.addend != 0 || !Reloc.isLoad (BitVec.ofNat 32 word) }
  | _, 7 => { slot := true }
  | _, 8 | _, 9 => { thread := !settled }
  | _, _ => {}

end Job

namespace Plan

private def refer (x : Plan) (r : Referent) (w : Job.Wants) : Plan := Id.run do
  let mut x := x
  if w.slot || w.stub then x := { x with slots := x.slots.add r }
  if w.stub then x := { x with stubs := x.stubs.add r }
  if w.thread then x := { x with threads := x.threads.add r }
  match r, x.job.resolved.home r with
  | .global name, .outside p =>
    x := { x with imports := x.imports.add name }
    if let .library k := p.origin then x := { x with loaded := x.loaded.add k }
  | _, _ => pure ()
  return x

/-- Libraries in the order of the command line. One that nothing uses is
left out if it says that this is fine or nobody named it. -/
private def loadedLibraries (j : Job) (used : Numbered Nat) : Numbered Nat := Id.run do
  let mut out := {}
  for l in j.linked, k in [0:j.linked.size] do
    if used.index.contains k || l.loading == .reexport ||
        !(l.implicit || l.library.deadStrippable || j.options.collectLibraries) then out := out.add k
  return out

def make (j : Job) : Result Plan := do
  let r := j.resolved
  for name in Job.roots j.options do
    require (r.home (r.named name) != .missing) s!"undefined symbol: {Archive.readable name}, named on the command line"
  for name in j.options.reexported do
    if Options.literal name then
      require (r.home (r.named name) matches .outside _) s!"{Archive.readable name} cannot be passed on, since no library has it"
  let pieces ← Pieces.make r
  let mut x : Plan := { job := j, pieces, live := (j.live pieces).toArray }
  let mut missing : Array (String × String) := #[]
  for g in r.table.globals do
    if (r.aliased g.name).isSome && r.home (r.named g.name) == .missing then
      missing := missing.push (r.follow g.name,r.table.files[g.chosen.elim 0 (·.file)]!)
  for (name,target,p) in j.reexports do
    require (p.origin matches .library _) s!"{Archive.readable name} cannot be passed on, since no library has it"
    x := x.refer (.global target) {}
  for p in pieces.all, live in x.live do
    let some file := p.file | continue
    if !live then continue
    for q in p.fixups do
      for t in q.target :: q.kind.minus.toList do
        let .symbol i := t | continue
        let s := r.referent file i
        if r.home s == .missing then
          missing := missing.push (match s with | .global n => n | .own .. => "a local symbol",r.table.files[file]!)
        x := x.refer s (if t == q.target && q.kind.minus.isNone then j.wants p q s else {})
  for f in pieces.functions do
    if let some s := f.personality then
      if !x.live[f.piece]! then continue
      if r.home s == .missing then missing := missing.push (match s with | .global n => n | _ => "",r.table.files[f.file]!)
      x := x.refer s { slot := true }
  if j.options.kind == .program then
    let entry := r.named j.options.entry
    if r.home entry matches .outside _ then x := x.refer entry { stub := true }
  if !missing.isEmpty then
    let names := (missing.foldl (fun (n : Numbered String) (name,_) => n.add name) {}).all.toList
    throw ("\n".intercalate (names.map fun name =>
      let files := (missing.toList.filter (·.1 == name)).map (·.2) |>.eraseDups
      s!"undefined symbol: {Archive.readable name}, referenced by {", ".intercalate (files.take 3)}"))
  let strict := r.files.foldl (init := HashSet.ofList (j.reexports.map (·.2.1))) fun out f =>
    f.symbols.foldl (init := out) fun out s =>
      if s.external && s.location matches .undefined && !s.weakReference then out.insert (r.follow s.name) else out
  return { x with strict, loaded := loadedLibraries j x.loaded }

variable (x : Plan)

/-- Whether the program can start without the name. -/
def optional (name : String) : Bool :=
  !x.strict.contains name || match x.job.resolved.home (.global name) with
    | .outside ⟨.library k,_,_⟩ => x.job.linked[k]!.loading == .weak
    | _ => false

/-- A position in the output's own list of libraries. -/
def origin (p : Provider) : Origin :=
  match p.origin with
  | .library k => .library (x.loaded.index.getD k 0)
  | o => o

/-- A library that every use can do without may be missing. -/
def loading (k : Nat) : Loading :=
  let l := x.job.linked[k]!
  if l.loading != .regular then l.loading else
  let names := x.imports.all.toList.filter fun n =>
    match x.job.resolved.home (.global n) with
    | .outside p => p.origin == .library k
    | _ => false
  if !names.isEmpty && names.all x.optional then .weak else .regular

def dependencies : Array Dependency := x.loaded.all.map fun k =>
  let l := x.job.linked[k]!.library
  ⟨l.installName,x.loading k,l.current,l.compatibility⟩

def chained : Bool := x.job.options.chains.getD (Options.chained x.job.arch x.job.platform)

/-- Live functions with their unwind records. -/
def functions : Array Function := x.pieces.functions.filter fun f => x.live[f.piece]! && f.length != 0

end Plan
end MachoLink
