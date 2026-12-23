import LinkReferenceUnfold
import SystemLinkUnwindBoth

/-! Unwind a file from another linker beside our own link of the same command. Both must have
every frame description, exception table and class of the inputs. The file comes first, then
these options, then the arguments of the linker:

- `--search=TYPE` shows what the C++ runtime does at each call site if a function there throws this type.
- `--convert=TYPE:BASE` shows whether a handler for the base takes the type.
- `--panics` shows what the Rust routine does at each instruction.

`--imports` shows which types of the C++ library a handler for another takes, and
`--lsda FILE SIZE` what the Rust routine does with an exception table alone. -/
namespace LinkReference.Command
open SystemLink SystemLink.Compare SystemLink.Unwinding
open Dynamic.RuntimeCompare.Unwind (array)
open Dynamic.RuntimeCompare.Unwind.Search (dispatch Decision matchesType)
open Dynamic.RuntimeCompare.Unwind.RustPersonality (Reply Phase respond)

private def fail (message : String) : IO α := throw (IO.userError message)

private def spellName (name : Name) := String.ofList (name.map Char.ofNat)

private def showDecision : Decision → String
  | .gap => "gap"
  | .propagate => "propagate"
  | .cleanup pad => s!"cleanup {pad}"
  | .handler pad index name => s!"handler {pad} {index} {(name.map spellName).getD "*"}"

private def showReply : Reply → String
  | .fatalSearch => "fatal-search"
  | .fatalCleanup => "fatal-cleanup"
  | .resume => "resume"
  | .found => "found"
  | .install pad => s!"install-{pad}"

/-- What the Rust routine replies in each phase, for each offset in the function. -/
private def showPanics (a : Lsda) (at_ : Nat) (data : List Nat) : IO Unit := do
  let some t := (a.decode data).toOption | fail "undecodable Rust LSDA"
  unless a.language.rustStd && a.Valid t && data == a.data do fail "invalid loaded Rust LSDA"
  let size := a.body.row.span.size
  IO.println s!"table {at_} {data.length} {size}"
  let b := array data
  for off in [:size] do
    let act := Dynamic.RuntimeCompare.Unwind.RustPersonality.inspect b t off
    let reply := fun phase => showReply (respond phase act)
    IO.println s!"{off} {reply .search} {reply .cleanup} {reply .forced}"

/-- One row for each type of the C++ library, with one digit for each possible handler. -/
private def showImports : IO Unit := do
  for src in Dynamic.Cxx.typeNames do
    let mut row := ""
    for dst in Dynamic.Cxx.typeNames do
      let some accept := matchesType [] src dst | fail "unknown imported throw type"
      row := row.push (if accept then '1' else '0')
    IO.println s!"{spellName src} {spellName (Dynamic.Cxx.typeVersion src)} {Dynamic.RuntimeCompare.typeSize src} {row}"

private def showSearch (a : Lsda) (code : Nat) (data : List Nat) (classes : List Dynamic.Rtti.Entry) (types : List String) : IO Unit := do
  let some t := (a.decode data).toOption | fail "undecodable LSDA"
  for c in t.sites do
    for type in types do
      let some d := dispatch a data classes (letters type) c.pc | fail s!"incomplete action search for {type}"
      unless dispatch a data classes (letters type) (c.pc+c.size-1) == some d do fail "different decision inside a call site"
      IO.println s!"{code} {c.pc} {c.size} {type} {showDecision d}"

def unwindBoth (path : String) (args : List String) : IO Unit := do
  let named := fun (key : String) => args.filterMap fun a => (a.dropPrefix? key).map (·.toString)
  let searched := named "--search="
  let converted := named "--convert="
  let panics := args.contains "--panics"
  let s ← interpret (args.filter fun a => a != "--panics" && !a.startsWith "--search=" && !a.startsWith "--convert=")
  let (x,_) ← System.plan s.job.unfolded
  let one ← IO.ofExcept x.emit
  let two ← IO.FS.readBinFile path
  let u ← IO.ofExcept (sameUnwind x one two ⟨s.job.folding,false⟩)
  let sight := u.right.sight
  let classes := u.classes.entries sight
  let mut frames := 0
  let mut tables := 0
  let mut others : List String := []
  for d in u.frames do
    let some code := sight.place d.code | continue
    frames := frames+1
    let some h := d.handler | continue
    match h.known with
    | .error e => others := e :: others
    | .ok k =>
      tables := tables+1
      let some a := sight.place h.table | fail "missing exception table"
      let some p := sight.view.offset two a k.payload.length | fail "missing exception table"
      let data := k.source.mask (Relr.Store.read (Relr.Elf.bytes two) p k.payload.length)
      if k.language.rustStd then
        if panics then showPanics k.source a data
      else if !searched.isEmpty then showSearch k.source code data classes searched
  for pair in converted do
    let [src,dst] := pair.splitOn ":" | fail "expected --convert=TYPE:BASE"
    let some found := Dynamic.Rtti.conversion classes (letters src) (letters dst) | fail s!"incomplete class graph for {src}"
    IO.println (if found.isSome then "match" else "skip")
  if searched.isEmpty && converted.isEmpty && !panics then
    IO.println s!"Both unwind {frames} functions with {tables} exception tables and {classes.length} classes in the same way."
    for e in others.eraseDups do
      IO.println s!"Did not read {others.count e} exception tables: {e}."

end LinkReference.Command

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | ["--imports"] => LinkReference.Command.showImports
    | ["--lsda",file,size] =>
      let some size := size.toNat? | throw (IO.userError "expected frame size")
      let data := (← IO.FS.readBinFile file).data.toList.map UInt8.toNat
      LinkReference.Command.showPanics ⟨.staticRust,0,0,⟨⟨⟨0,size⟩,0⟩,0,data,[],[]⟩⟩ 0 data
    | path::rest => LinkReference.Command.unwindBoth path rest
    | [] => throw (IO.userError "usage: SystemLinkUnwindMain FILE [--search=TYPE]... [--convert=TYPE:BASE]... [--panics] [LINKER ARGUMENT]...")
    return 0
  catch e =>
    IO.eprintln s!"link-reference: {e}"
    return 1
