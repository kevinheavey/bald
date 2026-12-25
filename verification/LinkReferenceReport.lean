import LinkReferenceSystem

/-! Reports about the inputs of a link, in the words of GNU ld or LLD: the files that it reads (-t), and where names
come from (-y and --cref). They read the inputs on their own, before the link. So they don't change it, and also help
if it fails. The reports about the output are in SystemLinkReport. -/
namespace LinkReference.System
open CoreLink (Disk)
open Command (Job)
open SystemLink (Input Resolved ObjectFile SharedFile)

inductive Use where
  | reference | definition | common | shared
  deriving DecidableEq

/-- An input of the link names something. -/
structure Mention where
  path : String
  name : String
  use : Use

/-- What the chosen files say about names. GNU ld also lists the names that a library needs. -/
def mentions (lld : Bool) (r : Resolved) : List Mention :=
  -- The linker makes up the other files.
  let own := r.files.toList.filter (!·.path.startsWith "<")
  let plain := fun (name : String) => (SystemLink.splitVersion name).1
  own.flatMap (fun f => (f.symbols.toList.filter fun s => s.binding != 0 && !s.name.isEmpty).map fun s =>
    ⟨f.path,plain s.name,match s.location with | .undefined => .reference | .common => .common | _ => .definition⟩) ++
  r.libraries.toList.flatMap fun l => (l.symbols.toList.filter fun s => !s.name.isEmpty && !s.hidden && (s.defined || !lld)).map fun s =>
    ⟨l.path,s.name,if s.defined then .shared else .reference⟩

/-- The lines of -y for these names. -/
def traces (lld : Bool) (names : List String) (ms : List Mention) : List String :=
  (ms.filter (names.contains ·.name)).map fun m =>
    let what := match m.use with
      | .reference => "reference to"
      | .definition => "definition of"
      | .common => if lld then "common definition of" else "definition of"
      | .shared => if lld then "shared definition of" else "definition of"
    s!"{m.path}: {what} {m.name}"

/-- The table of --cref. The file that defines a name comes first. GNU ld sorts the names, and LLD
only lists those of objects. -/
def crossReferences (lld : Bool) (ms : List Mention) : String :=
  let files := ms.foldl (init := (Std.HashMap.emptyWithCapacity : Std.HashMap String (List Mention))) fun t m =>
    t.insert m.name (m :: t.getD m.name [])
  let shown := fun (m : Mention) => !lld || m.use != .shared
  let names := ((ms.filter shown).foldl (init := ((#[],{}) : Array String × Std.HashSet String)) fun (out,seen) m =>
    if seen.contains m.name then (out,seen) else (out.push m.name,seen.insert m.name)).1.toList
  let names := if lld then names else names.mergeSort fun a b => decide (a ≤ b)
  let column := 50
  let row := fun (name path : String) =>
    let start := if name.length < column then name.pushn ' ' (column-name.length) else if lld then name ++ " " else name ++ "\n" ++ "".pushn ' ' column
    start ++ path ++ "\n"
  "\nCross Reference Table\n\n" ++ row "Symbol" "File" ++ String.join (names.map fun name =>
    let (users,makers) := (files.getD name []).reverse.partition (·.use == .reference)
    match ((makers ++ users).map (·.path)).eraseDups with
    | [] => ""
    | p::ps => row name p ++ String.join (ps.map (row "" ·)))

/-- What a report says before the link. -/
structure Survey where
  /-- For standard output. -/
  files : List String := []
  names : List String := []
  cross : String := ""

/-- LLD writes everything to standard output. -/
def Survey.print (s : Survey) (lld : Bool) : IO Unit := do
  for path in s.files do IO.println path
  for line in s.names do if lld then IO.println line else IO.eprintln s!"link-reference: {line}"

/-- GNU ld follows an archive by the objects that it takes from it, if -t comes twice. -/
def withMembers (chosen : List String) : List String → List String
  | [] => []
  | path::rest =>
    let (mine,others) := chosen.partition (·.startsWith (path ++ "("))
    path :: mine.map (fun m => s!"({path}){((m.drop (path.length+1)).dropEnd 1).toString}") ++ withMembers others rest

private partial def openedPaths (chosen : Std.HashSet String) : Input → List String
  | .object f => [f.path]
  | .archive files _ => (files.toList.map (·.path)).filter chosen.contains
  | .shared l _ => [l.path]
  | .group xs => xs.flatMap (openedPaths chosen)
  | .behind _ | .asks _ => []

/-- Read and choose the inputs for the reports. A link that fails here says why by itself. -/
def survey (j : Job) : IO Survey := do
  let lld := j.options.flavor == some .lld
  let count := j.given.count "--trace"
  let cross := j.last ["--cref","--no-cref"] == some "--cref"
  if count == 0 && j.traced.isEmpty && !cross then return {}
  let (src,text) ← j.read
  let all := if count == 0 then [] else ScriptSource.pathsOf src.files
  try
    let machine ← target src
    let o ← try settings j machine text catch _ => settings j machine none
    let inputs ← openInputs ⟨j.finish,o⟩ src.files
    let r ← IO.ofExcept (SystemLink.select o inputs)
    let ms := mentions lld r
    let chosen := Std.HashSet.ofList (r.files.toList.map (·.path))
    return {
      files := if count == 0 then [] else if lld then inputs.flatMap (openedPaths chosen) else
        if count == 1 then all else withMembers (r.files.toList.map (·.path)) all
      names := traces lld j.traced ms
      cross := if cross then crossReferences lld ms else ""}
  catch _ => return {files := all}

end LinkReference.System
