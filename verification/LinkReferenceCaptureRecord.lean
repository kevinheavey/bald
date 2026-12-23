import CoreLinkDisk
import CoreLinkSha
import Lean.Data.Json

/-! The record that `bald-validate-capture` makes of one link: the command,
each lookup of a file and its result, and the output. Contents are kept once under
their SHA-256. Paths in the record only name lookups and are never opened. -/
namespace LinkReference.Captured
open Lean CoreLink Std

/-- A name that the link looked up, and the digest of the file there, if any. -/
structure Row where
  path : String
  digest : Option String

structure Manifest where
  directory : String
  arguments : List String
  environment : List (String × String)
  driver : String
  driverDigest : String
  rows : List Row
  /-- Options that the recorder keeps without judging them. -/
  unchecked : List String
  output : String

/-! ## Reading a manifest -/

/-- The members of an object that has exactly these. -/
private def members (what : String) (names : List String) (j : Json) : Result (String → Json) := do
  let .ok found := j.getObj? | throw s!"{what}: expected an object"
  for (name,_) in found.toList do
    require (names.contains name) s!"{what}: unknown field {name}"
  for name in names do
    require (found.get? name).isSome s!"{what}: missing field {name}"
  return fun name => (found.get? name).getD .null

private def text (what : String) (j : Json) : Result String := do
  let .ok s := j.getStr? | throw s!"{what}: expected a string"
  require (!s.contains '\x00') s!"{what}: unexpected NUL"
  return s

private def list (what : String) (j : Json) : Result (List Json) := do
  let .ok xs := j.getArr? | throw s!"{what}: expected a list"
  return xs.toList

def isDigest (s : String) : Bool :=
  s.length == 64 && s.toList.all fun c => c.isDigit || 'a' ≤ c && c ≤ 'f'

private def digest (what : String) (j : Json) : Result String := do
  let s ← text what j
  require (isDigest s) s!"{what}: expected a SHA-256 digest"
  return s

private def absolute (what : String) (j : Json) : Result String := do
  let s ← text what j
  require (s.startsWith "/") s!"{what}: expected an absolute path"
  return s

private def row (j : Json) : Result Row := do
  let get ← members "file" ["path","sha256"] j
  let path ← absolute "file path" (get "path")
  return ⟨path,← if (get "sha256").isNull then pure none else some <$> digest path (get "sha256")⟩

/-- What compilers tell their linker, and the setting that the edit harness makes. None of
them changes what the link means. -/
private def harmless (name value : String) : Bool :=
  ["COLLECT_GCC","COLLECT_GCC_OPTIONS","COLLECT_LTO_WRAPPER","COMPILER_PATH","GCC_EXEC_PREFIX","LIBRARY_PATH",
   "OFFLOAD_TARGET_DEFAULT","OFFLOAD_TARGET_NAMES"].contains name ||
  name == "BALD_INTERNAL_REPLACE_SPACING" && value == "0"

def Manifest.parse (source : String) : Result Manifest := do
  let j ← Json.parse source
  let get ← members "manifest" ["version","record","driver","driver_sha256","files","unchecked","output_sha256"] j
  require (get "version" == 1) "unsupported version of the capture format"
  let record ← members "record" ["cwd","argv","environment"] (get "record")
  let .ok variables := (record "environment").getObj? | throw "environment: expected an object"
  let environment ← variables.toList.mapM fun (name,value) => return (name,← text name value)
  for (name,value) in environment do
    require (harmless name value) s!"unexpected environment variable {name}"
  return {
    directory := ← absolute "cwd" (record "cwd")
    arguments := ← (← list "argv" (record "argv")).mapM (text "argv")
    environment
    driver := ← absolute "driver" (get "driver")
    driverDigest := ← digest "driver" (get "driver_sha256")
    rows := ← (← list "files" (get "files")).mapM row
    unchecked := ← (← list "unchecked" (get "unchecked")).mapM (text "unchecked")
    output := ← digest "output" (get "output_sha256")}

/-- The arguments for our own link. Bald behaves like LLD unless it is told or
called otherwise, and `--flavor` comes first where it is given. -/
def Manifest.command (m : Manifest) : Result (List String) := do
  let name := ((m.driver.splitOn "/").getLast?).getD ""
  if ["bald","bald-elf"].contains name && m.arguments.head? == some "--flavor" then return m.arguments
  if ["ld.bfd","x86_64-linux-gnu-ld.bfd"].contains name then return m.arguments
  if ["bald","bald-elf","ld","ld.lld","x86_64-linux-gnu-ld","x86_64-linux-gnu-ld.lld"].contains name then
    return "--flavor"::"ld.lld"::m.arguments
  throw s!"unknown linker {name}"

/-! ## The files of the link -/

/-- One spelling for a path seen from a directory. `..` stays, as a symbolic link
before it can change what it means. -/
def normal (directory path : String) : String :=
  let full := if path.startsWith "/" then path else s!"{directory}/{path}"
  "/" ++ "/".intercalate ((full.splitOn "/").filter fun part => part != "" && part != ".")

/-- Contents that have been checked against their digest. -/
structure Blob where
  digest : String
  bytes : ByteArray
  authentic : hex (Sha.sha256 bytes) = digest

def Blob.check (digest : String) (bytes : ByteArray) : Result Blob :=
  if h : hex (Sha.sha256 bytes) = digest then .ok ⟨digest,bytes,h⟩
  else .error s!"SHA-256 mismatch: {digest}"

/-- What is at each normal path, if the link looked. -/
abbrev Table := HashMap String (Option Blob)

/-- Enter one result. Two lookups of a file cannot differ. -/
private def enter (table : Table) (path : String) (found : Option Blob) : Result Table := do
  if let some old := table[path]? then
    require (old.map (·.digest) == found.map (·.digest)) s!"inconsistent observations of {path}"
    return table
  return table.insert path found

def Manifest.table (m : Manifest) (blobs : HashMap String Blob) : Result Table := do
  let mut table : Table := {}
  for r in m.rows do
    let found ← match r.digest with
      | none => pure none
      | some d => do
        let some b := blobs[d]? | throw s!"missing contents of {r.path}"
        pure (some b)
    table ← enter table (normal m.directory r.path) found
  if let some seen := table[normal m.directory m.driver]? then
    require (seen.map (·.digest) == some m.driverDigest) "inconsistent observations of the linker"
  return table

/-- The recorded files, as the link names them. Any other name is unknown. -/
def files (directory : String) (table : Table) : Files where
  read path := (table[normal directory path]?).join.map (·.bytes)
  canonical := normal directory
  known path := (table[normal directory path]?).isSome

/-- A file system on which every recorded lookup has the recorded result. -/
def Matches (directory : String) (table : Table) (disk : Files) : Prop :=
  ∀ path found, table[normal directory path]? = some found →
    disk.known path = true ∧ disk.read path = found.map (·.bytes) ∧ disk.canonical path = normal directory path

theorem Matches.within {directory : String} {table : Table} {disk : Files} (h : Matches directory table disk) :
    (files directory table).Within disk := by
  intro path known
  obtain ⟨found,hit⟩ := Option.isSome_iff_exists.mp known
  obtain ⟨there,read,name⟩ := h path found hit
  exact ⟨there,by simp only [files,hit,Option.join_some,read],name⟩

end LinkReference.Captured
