import LinkReferenceOptions
import LinkReferenceArchiveIO

/-! Everything the linker learns from the file system. Later stages
work on the returned bytes and never reopen a file. -/
namespace LinkReference.Command
open CoreLink (Disk)
open Relr.Elf

/-- Split a response file as GNU ld does: whitespace separates words,
quotes group them and a backslash takes the next character literally. -/
def splitWords (s : String) : List String := Id.run do
  let mut words := #[]
  let mut word := ""
  let mut started := false
  let mut quote : Option Char := none
  let mut escaped := false
  for c in s.toList do
    if escaped then
      word := word.push c
      escaped := false
    else if c == '\\' then
      started := true
      escaped := true
    else if quote.isSome then
      if quote == some c then quote := none else word := word.push c
    else if c == '"' || c == '\'' then
      started := true
      quote := some c
    else if c.isWhitespace || c == '\x0b' || c == '\x0c' then
      if started then words := words.push word
      word := ""
      started := false
    else
      started := true
      word := word.push c
  if started then words := words.push word
  return words.toList

/-- As in GNU ld, a name that cannot be opened stays an ordinary
argument. The depth bound stops a file that includes itself. -/
def expandResponses [Disk m] : Nat → List String → m (List String)
  | 0,_ => Disk.fail "response files are nested too deeply"
  | fuel+1,args => do
    let parts ← args.mapM fun arg => do
      let path := (arg.drop 1).toString
      if arg.startsWith "@" && (← Disk.present path) then
        expandResponses fuel (splitWords (← Disk.text path))
      else pure [arg]
    return parts.flatten

/-- GCC marks an object holding only intermediate code in the header of
its .gnu.lto_.lto section. Objects that also hold machine code link as
usual, without their .gnu.lto_ sections. -/
def slim (b : ByteArray) : Bool := Id.run do
  if b.size < 64 || number b 0 4 != 0x464c457f then return false
  let table := number b 40 8
  let strings := number b (table + 64*number b 62 2 + 24) 8
  let mark := ".gnu.lto_.lto.".toUTF8.data.toList.map UInt8.toNat
  for i in [1:number b 60 2] do
    let h := table + 64*i
    let name := strings + number b h 4
    if (List.range mark.length).map (fun k => bytes b (name+k)) == mark then
      return number b (number b (h+24) 8 + 4) 1 != 0
  return false

def isBitcode (b : ByteArray) : Bool := number b 0 4 == 0xdec04342

inductive Content where
  | object (b : ByteArray)
  | shared (b : ByteArray)
  | archive (a : Archive)

/-- Only a compiler can turn these files into machine code. -/
def compiled [Disk m] (path : String) (b : ByteArray) : m Unit := do
  if isBitcode b || slim b then
    Disk.fail s!"{path} needs link-time compilation (LTO), which is not supported"

def openInput [Disk m] (path : String) (whole : Bool) : m Content := do
  let b ← Disk.read path
  if isArchive b || Thin.magic b then return .archive (← Archive.snapshot path b whole)
  compiled path b
  -- Objects of any architecture pass here. Their own readers report
  -- malformed files with more context than this classification has.
  if b.size ≥ 64 && number b 0 4 == 0x464c457f && number b 16 2 == 3 then return .shared b
  return .object b

/-- Open the inputs in link order, expanding scripts and -l names. The
script text still has to be interpreted by the placement stage. -/
def Job.read [Disk m] (j : Job) : m (ScriptSource.State × Option String) := do
  let (s,script) ← ScriptSource.read j.searchDirs j.sysroot j.inputs
  if let some m := j.machine then
    unless s.machine.all (· == m) do Disk.fail "script target disagrees with -m"
  return ({s with machine := s.machine <|> j.machine},script)

/-- Publish under a new name only. Checks and repairs rely on earlier
images staying as they were. -/
def writeImage (path : String) (b : ByteArray) (executable : Bool) : IO Unit := do
  IO.FS.withFile path .writeNew fun f => f.write b
  if executable then
    let shared := {read := true, execution := true}
    IO.setAccessRights path {user := {shared with write := true}, group := shared, other := shared}

/-- Replace any earlier output in one step, as compiler drivers expect.
A running program keeps the file it was started from. -/
def replaceImage (path : String) (b : ByteArray) (executable : Bool) : IO Unit := do
  let part := s!"{path}.part{← IO.Process.getPID}"
  try
    writeImage part b executable
    IO.FS.rename part path
  catch e =>
    if ← System.FilePath.pathExists part then IO.FS.removeFile part
    throw e

end LinkReference.Command
