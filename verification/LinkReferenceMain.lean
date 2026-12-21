import LinkReferenceStripped
import LinkReferenceWhole

/-! Small Linux front end. Only the IO boundary handles filenames.
The checks read the same input snapshots as the producer. -/
open LinkReference LinkObjects

private def usage :=
  "usage: link-reference (-o|--check|--audit|--audit-stripped) FILE [-e NAME] [-u NAME] " ++
  "[--gc-sections] [--defsym=NAME=VALUE] " ++
  "[--whole-archive|--no-whole-archive] " ++
  "[--fortran-common|--no-fortran-common|--archive-mode=gnu] OBJ... [ARCHIVE... | --start-group ARCHIVE... --end-group]"

private def symbol (raw : String) : ResultOf SymbolName := do
  let xs := raw.toUTF8.data.toList.map UInt8.toNat
  if h : xs ≠ [] ∧ 0 ∉ xs ∧ ∀ x ∈ xs, x < 256 then
    return ⟨xs,h.1,h.2.1,h.2.2⟩
  throw "invalid symbol name"

private def numberArg (s : String) : ResultOf Nat := do
  let hex := s.startsWith "0x" || s.startsWith "0X"
  let digits := if hex then (s.drop 2).toString else s
  if digits.isEmpty || (!hex && digits.length > 1 && digits.startsWith "0") then throw usage
  let base := if hex then 16 else 10
  let mut value := 0
  for c in digits.toList do
    let d := "0123456789abcdef".toList.idxOf c.toLower
    if d ≥ base then throw usage
    value := value * base + d
    if value ≥ 2^64 then throw "assignment outside ELF64"
  return value

private def definition (raw : String) : ResultOf Assignment := do
  let [name,value] := raw.splitOn "=" | throw usage
  return ⟨← symbol name,← numberArg value⟩

private structure Arguments where
  options : LinkOptions := {}
  gc : Bool := false
  whole : Bool := false
  files : List (String × Bool) := []
  group : List String := []

private def option (a : Arguments) (flag arg : String) : ResultOf Arguments := do
  match flag with
  | "-e" | "--entry" =>
    return { a with options.start := ← symbol arg }
  | "-u" | "--undefined" =>
    return { a with options.forced := (← symbol arg) :: a.options.forced }
  | "--defsym" =>
    return { a with options.definitions := (← definition arg) :: a.options.definitions }
  | _ => throw usage

private def parse (a : Arguments) : List String → ResultOf Arguments
  | [] => return a
  | "--" :: files => return { a with files := (files.reverse.map (·,a.whole)) ++ a.files }
  | "--whole-archive" :: rest => parse { a with whole := true } rest
  | "--no-whole-archive" :: rest => parse { a with whole := false } rest
  | "--start-group" :: rest => do
    if a.whole then throw usage
    let "--end-group" :: names := rest.reverse | throw usage
    if names.isEmpty || names.any (fun n => n.startsWith "-") then throw usage
    return { a with group := names.reverse }
  | "--fortran-common" :: rest => parse { a with options.archiveMode := .fortran } rest
  | "--no-fortran-common" :: rest => parse { a with options.archiveMode := .lazy } rest
  | "--archive-mode=gnu" :: rest => parse { a with options.archiveMode := .gnu } rest
  | "--gc-sections" :: rest => parse { a with gc := true } rest
  | "--no-gc-sections" :: rest => parse { a with gc := false } rest
  | arg :: rest => do
    if ["-e","--entry","-u","--undefined","--defsym"].contains arg then
      let value :: tail := rest | throw usage
      parse (← option a arg value) tail
    else if arg.startsWith "-" then
      let some flag := ["--entry","--undefined","--defsym"].find? (fun f => arg.startsWith (f ++ "="))
        | throw usage
      parse (← option a flag (arg.drop (flag.length + 1)).toString) rest
    else parse { a with files := (arg,a.whole) :: a.files } rest

private def readRequest (args : List String) : IO Request := do
  let a ← IO.ofExcept (parse {} args)
  let opt := { a.options with
    forced := a.options.forced.reverse
    definitions := a.options.definitions.reverse }
  if a.files.isEmpty && a.group.isEmpty then throw (IO.userError usage)
  let files ← a.files.reverse.mapM fun (name,whole) => do
    let b ← IO.FS.readBinFile name
    return (b,whole)
  let lazyArchive := fun (b,whole) => isArchive b && !whole
  let early := files.takeWhile fun x => !lazyArchive x
  let trailing := files.drop early.length
  let required := early.map fun (b,_) =>
    if isArchive b then Whole.Input.archive b else Whole.Input.object b
  let objects ← IO.ofExcept (Whole.expand 0 required)
  if !a.group.isEmpty then
    let archives ← a.group.mapM fun (name : String) => IO.FS.readBinFile name
    if !trailing.isEmpty || !archives.all isArchive then
      throw (IO.userError "expected regular objects followed by a group of archives")
    return ⟨objects,archives,a.gc,opt⟩
  if !trailing.all lazyArchive then throw (IO.userError "expected archives after all regular objects")
  return ⟨objects,trailing.map Prod.fst,a.gc,opt⟩

def main (args : List String) : IO Unit := do
  let mode :: name :: tail := args | throw (IO.userError usage)
  unless ["-o","--check","--audit","--audit-stripped"].contains mode do throw (IO.userError usage)
  let r ← readRequest tail
  match mode with
  | "-o" =>
    let b ← IO.ofExcept (link r)
    IO.FS.withFile name .writeNew fun f => f.write b
    IO.setAccessRights name {user := {read := true, write := true, execution := true}}
  | "--check" =>
    unless check r (← IO.FS.readBinFile name) do
      throw (IO.userError "image does not satisfy the reference layout")
  | _ =>
    let j ← IO.ofExcept (prepare r)
    let audit := if mode == "--audit-stripped" then Stripped.audit else auditImage
    let _ ← IO.ofExcept (audit j (← IO.FS.readBinFile name))
    pure ()
