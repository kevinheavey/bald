import SelectionStage
import LinkReferenceDriver
import LinkReferenceUnfold

/-! Read what Bald chose from `selection_stage.py`, which takes it from Bald's reports and symbol tables, and check that it `Fits`. Then
change one choice at a time, which has to be noticed. The arguments are the report, `--` and those of the linker. -/
namespace SystemLink.Stages
open Std LinkReference LinkReference.Command Meaning

/-- A name in the symbol table of the output, or one that the loader looks for. -/
structure Seen where
  value : Nat
  thread : Bool
  absolute : Bool
  visibility : Nat
  size : Nat

structure Report where
  files : List String := []
  libraries : List String := []
  /-- File and name of the sections that Bald removes, one for each line. -/
  gone : HashMap (String × String) Nat := {}
  /-- Where the sections are. -/
  parts : HashMap (String × String) (List Nat) := {}
  template : Nat := 0
  /-- A hidden name can be local in the output, and other local symbols can have the same name. -/
  seen : HashMap String (List Seen) := {}
  exports : HashSet Export := {}
  /-- Names from libraries, with the library and version that the file asks for. -/
  asked : HashMap String (List (Option String × Option String)) := {}

private def optional (s : String) : Option String := if s.isEmpty then none else some s

def Report.read (text : String) : Except String Report := do
  let mut r : Report := {}
  for line in text.splitOn "\n" do
    if line.isEmpty then continue
    match line.splitOn "\t" with
    | ["file",name] => r := {r with files := name :: r.files}
    | ["library",name] => r := {r with libraries := name :: r.libraries}
    | ["gone",file,name] => r := {r with gone := r.gone.insert (file,name) (r.gone.getD (file,name) 0+1)}
    | ["part",file,name,at_] => r := {r with parts := r.parts.insert (file,name) (at_.toNat! :: r.parts.getD (file,name) [])}
    | ["template",at_] => r := {r with template := at_.toNat!}
    | ["symbol",name,value,kind,place,visibility,size] =>
      r := {r with seen := r.seen.insert name (⟨value.toNat!,kind == "6",place == "65521",visibility.toNat!,size.toNat!⟩ :: r.seen.getD name [])}
    | ["export",name,version,hidden] => r := {r with exports := r.exports.insert (name,(optional version).map (·,hidden == "1"))}
    | ["asks",name,library,version] => r := {r with asked := r.asked.insert name ((optional library,optional version) :: r.asked.getD name [])}
    | _ => throw s!"bad line {line}"
  return {r with files := r.files.reverse, libraries := r.libraries.reverse}

/-- The definition that the file shows for a name, by its address, or none if that does not decide it. -/
def Report.home (r : Report) (p : Selection) (defined : HashMap String (List (Nat × InputSymbol))) (us : Array Unit) (name : String) : Option Home := do
  let (base,version) := splitVersion name
  if let some asked := r.asked[base]? then
    -- A name without a version does not say from which library it is.
    let [(library,own)] := asked.filter fun x => version.all fun v => x.2 == some v | none
    return .library (← library) own
  let all ← r.seen[name]?
  let source := p.link.source
  let rows := (defined.getD name []).map fun (f,y) => (f,source.files[f]!,y)
  let hits : List Home := all.flatMap fun s => rows.filterMap fun (f,file,y) => match y.location with
    | .absolute => if s.absolute && y.value == s.value then some (Home.absolute y.value) else none
    | .inside n =>
      let d := file.sections[n]!
      let at_ := s.value + if d.tls then r.template else 0
      if s.thread == d.tls && (r.parts.getD (file.path,d.name) []).any (·+y.value == at_) then some (.inside us[f]! n y.value) else none
    | .common =>
      -- The file does not say what the alignment has to be.
      if (r.parts.getD (file.path,"COMMON") []).contains (s.value + if s.thread then r.template else 0) then
        some (.tentative s.size (match Chosen.home p (source.index.getD name 0) with | .tentative _ n => n | _ => 0)) else none
    | _ => none
  match hits.eraseDups with
  | [x] => return x
  | [] =>
    guard rows.isEmpty
    let [s] := all | none
    return if s.absolute && Chosen.home p (source.index.getD name 0) matches .absolute _ then .absolute s.value else .linker
  | _ => none

/-- What Bald chose, and the names for which its file does not show it. Those get the Lean linker's choice. -/
def Report.chosen (r : Report) (p : Selection) : Chosen × List String := Id.run do
  let source := p.link.source
  let us := Chosen.units p
  let mut defined := {}
  for f in [:source.files.size] do
    if !Chosen.added source.files[f]! then
      for y in source.files[f]!.symbols do
        if y.binding != 0 && y.location != .undefined then
          for n in definedNames y.name do defined := defined.insert n ((f,y) :: defined.getD n [])
  let mut kept := {}
  for f in [:source.files.size] do
    let file := source.files[f]!
    for d in file.sections do
      let gone := r.gone.getD (file.path,d.name) 0
      -- If only some sections of this name are gone, the report does not say which.
      if gone == 0 || gone < (file.sections.filter fun x => x.name == d.name && x.alloc && !source.dropped[f]!.contains x.index).size then kept := kept.insert (us[f]!,d.index)
  let storage := (source.files.filter (·.path == "<common>")).toList.flatMap fun f => f.symbols.toList.map (·.name)
  let mut homes := {}
  let mut unread := []
  for k in [:source.globals.size] do
    let name := p.link.name k
    match r.home p defined us name with
    | some h => homes := homes.insert name h
    | none =>
      homes := homes.insert name (Chosen.homeIn p us k)
      unread := name :: unread
  return ({files := Chosen.numbered r.files, libraries := r.libraries, homes, visibility := r.seen.filterMap fun _ l => l.head?.map (·.visibility), exports := r.exports, kept, storage := .ofList storage},unread)

private def show_ (p : Selection) (c : Chosen) : String :=
  let at_ := fun (s : Section) => let f := p.link.source.files[s.1]!; s!"{f.path}:{f.sections[s.2]!.name}"
  let failed := (c.conditions p).filterMap fun x => if x.2 then none else some x.1
  let more := (if failed.contains "files" then [s!"{c.files.map (·.1)} and not {(p.link.source.files.filter (!Chosen.added ·)).map (·.path)}"] else []) ++ (if failed.contains "libraries" then [s!"{c.libraries}"] else []) ++
    (c.moved p).map (fun k => s!"{p.link.name k}: {repr (c.homes[p.link.name k]?)} and not {repr (Chosen.home p k)}") ++
    (c.shown p).map (fun k => s!"visibility of {p.link.name k}") ++ (c.misexported p).map (fun x => s!"export {x.1} {x.2.map (·.1)}") ++ (c.lost p).map (s!"lost {at_ ·}")
  s!"{", ".intercalate failed}: {"; ".intercalate (more.take 4)}".replace "\n" " "

/-- Other choices, each different in one respect that matters. -/
def Chosen.spoiled (p : Selection) (c : Chosen) : List (String × Chosen) :=
  let all := Chosen.known p
  let us := Chosen.units p
  -- Each takes as long as the check itself.
  let most := if p.atoms.size > 200 then 2 else 20
  -- A section that only refers to itself can go.
  let needed := ((Chosen.roots p).flatMap (Chosen.target p all) ++ p.atoms.toList.flatMap fun a =>
    let s := (a.file,a.data.index)
    if Frames.named a.data || !c.keepsIn p us s then [] else
      ((Chosen.original p a).relocs.toList.flatMap fun r => Chosen.target p all (p.link.key a.file r.symbol)).filter (· != s))
  let needed := (HashSet.ofList needed).toList
  let own := ((exported p.options p.link).map (Chosen.exportOf p)).eraseDups
  ((HashSet.ofList (c.used p)).toList.take most).map (fun k => ("definition",{c with homes := c.homes.insert (p.link.name k) (if Chosen.homeIn p us k == .linker then .missing else .linker)})) ++
    ((needed.filter fun s => p.link.source.files[s.1]!.path != "<common>").take most).map (fun s => ("section",{c with kept := c.kept.erase (us[s.1]!,s.2)})) ++
    (own.take most).map (fun x => ("export",{c with exports := c.exports.erase x})) ++
    ((List.range c.files.length).take most).map (fun i => ("file",{c with files := c.files.eraseIdx i}))

def check (args : List String) : IO UInt32 := do
  let (files,rest) := args.span (· != "--")
  let [path] := files | throw (IO.userError "expected one report")
  let r ← IO.ofExcept (Report.read (← IO.FS.readFile path))
  let (inv,raw) := LinkReference.Invocation.checker (rest.drop 1)
  let state ← inv.interpret raw
  let p : Selection ← LinkReference.System.program state.job.unfolded
  let (_,_,inputs) ← LinkReference.System.opened state.job.unfolded
  if let some why := LinkReference.System.beyond inputs p then
    IO.println s!"outside: {why}"
    return 3
  let (c,unread) := r.chosen p
  -- Bald keeps more under `--gc-sections`, and that has to fit, too.
  let extra := c.extra p
  if !p.allows extra then
    let known := p.sections
    let odd := extra.filter (!p.spare known (.ofList extra) p.enclosed ·)
    IO.println s!"extra: {", ".intercalate ((odd.take 4).map fun s => let f := p.link.source.files[s.1]!; s!"{f.path}:{f.sections[s.2]!.name}")}"
    return 1
  let p := p.grown extra
  let used := (HashSet.ofList (c.used p)).toList
  let open_ := (used.filter fun k => unread.contains (p.link.name k)).map p.link.name
  if !decide (c.Fits p) then
    IO.println s!"differs {show_ p c}"
    return 1
  let bad := c.spoiled p
  let missed := bad.filter fun x => decide (x.2.Fits p)
  if let x :: _ := missed then
    IO.println s!"missed {missed.length} of {bad.length}, first a {x.1}"
    return 1
  IO.println s!"fits: {used.length} names, {open_.length} not shown, {bad.length} changes, {extra.length} more sections; {" ".intercalate (open_.take 8)}"
  return 0

end SystemLink.Stages

def main (args : List String) : IO UInt32 := do
  try SystemLink.Stages.check args
  catch e => IO.eprintln s!"link-reference: {e}"; return 2
