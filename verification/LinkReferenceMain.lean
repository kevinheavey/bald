import LinkReferenceSpec

/-! Small Linux front end. Only the IO boundary handles filenames.
Both checks read the same input snapshots as the producer. -/
open LinkReference

private def usage :=
  "usage: link-reference (-o|--check|--audit) FILE [--gc-sections] [--defsym=setting=N] OBJ... [ARCHIVE]"

private def readRequest (args : List String) : IO Request := do
  let gc := args.head? == some "--gc-sections"
  let rest := if gc then args.drop 1 else args
  let mut names := rest
  let mut setting := none
  if let some arg := rest.head? then
    if arg.startsWith "--defsym=setting=" then
      let some n := (arg.drop "--defsym=setting=".length).toNat? | throw (IO.userError usage)
      unless n < 2^64 do throw (IO.userError "assignment outside ELF64")
      names := rest.drop 1
      setting := some n
  if names.isEmpty || names.any (·.startsWith "-") then throw (IO.userError usage)
  let files ← names.mapM fun (name : String) => IO.FS.readBinFile name
  let some last := files.getLast? | throw (IO.userError usage)
  if (last.extract 0 8).data == "!<arch>\n".toUTF8.data then
    return ⟨files.dropLast,some last,gc,setting⟩
  return ⟨files,none,gc,setting⟩

def main (args : List String) : IO Unit := do
  let mode :: name :: tail := args | throw (IO.userError usage)
  unless ["-o","--check","--audit"].contains mode do throw (IO.userError usage)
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
    let _ ← IO.ofExcept (auditImage j (← IO.FS.readBinFile name))
    pure ()
