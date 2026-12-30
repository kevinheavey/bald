import MachoLinkReadCommands
import MachoLinkReadYaml
import Std.Data.HashSet.Basic

/-! Text stubs, which stand for dylibs when linking. Versions 1 to 4 are
YAML and version 5 is JSON. All are read into a `Stub`, and the names for
one target are then chosen in one place. -/
namespace MachoLink
open CoreLink Read Yaml

/-- What a library is needed for. -/
structure Wanted where
  arch : Arch
  /-- PLATFORM_*. -/
  platform : Nat
  deriving DecidableEq, Repr, Inhabited

namespace Read

/-- An architecture as spelled in a stub, and a platform. -/
abbrev Slice := String × Nat

/-- Something in a stub that holds for some targets, or for all. -/
structure For (α : Type) where
  targets : Option (List Slice)
  items : List α

/-- The description of one library, for every target. -/
structure Stub where
  installName : String
  current : Nat
  compatibility : Nat
  /-- With the oldest system version, if the stub has one. -/
  targets : List (Slice × Nat)
  exports : List (For LibraryExport) := []
  reexports : List (For String) := []
  runpaths : List (For String) := []
  clients : List (For String) := []
  umbrella : List (For String) := []

def platformNames := [
  ("macos",1),("ios",2),("tvos",3),("watchos",4),("bridgeos",5),("maccatalyst",6),("ios-simulator",7),
  ("tvos-simulator",8),("watchos-simulator",9),("driverkit",10),("xros",11),("xros-simulator",12)]

/-- A target such as `arm64-ios-simulator`. Unknown platforms are kept as
zero, which nothing asks for. -/
def readTarget (s : String) : Result Slice := do
  let arch := s.toList.takeWhile (· != '-')
  let platform := s.toList.drop (arch.length+1)
  require (!arch.isEmpty && !platform.isEmpty) s!"invalid target {s}"
  -- Such a number stands for a platform that the writer of the stub had no name for.
  require (platform.head? != some '<') "a platform by its number"
  return (String.ofList arch,(platformNames.lookup (String.ofList platform)).getD 0)

/-- The number that decimal digits stand for. -/
def decimal (digits : List Char) : Option Nat :=
  if digits.isEmpty then none
  else digits.foldlM (init := 0) fun n c => if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then some (10*n+(c.toNat-48)) else none

/-- What lies between dots. -/
def fields : List Char → List (List Char)
  | [] => [[]]
  | c::cs => if c = '.' then []::fields cs else match fields cs with
    | f::fs => (c::f)::fs
    | [] => [[c]]

/-- A version such as 1.2.3, packed as in LC_ID_DYLIB. -/
def readVersion (s : String) : Result Nat := do
  let some parts := (fields s.toList).mapM decimal | throw s!"invalid version {s}"
  let part := (parts[·]?.getD 0)
  require (parts.length ≤ 3 && part 0 < 2^16 && part 1 < 2^8 && part 2 < 2^8) s!"invalid version {s}"
  return part 0*2^16+part 1*2^8+part 2

def version (n : Node) (key : String) : Result Nat :=
  match n.get? key with
  | none => return 0x10000
  | some v => do readVersion (← v.string key)

/-- The first versions put the underscore of C names before Objective-C names. -/
def bare (v : Nat) (s : String) : String :=
  match s.toList with
  | '_'::cs => if v ≤ 2 then String.ofList cs else s
  | _ => s

/-- What the lists of names are called. -/
structure Keys where
  plain : String
  threads : String
  classes : String
  types : String
  variables : String
  weak : String

/-- Every name that a set of symbols defines. The runtime names of
Objective-C classes and variables are built from what the source calls them. -/
def namesOf (k : Keys) (n : Node) (objc : String → String) : Result (List LibraryExport) := do
  let plain ← n.strings k.plain
  let threads ← n.strings k.threads
  let classes ← n.strings k.classes
  let types ← n.strings k.types
  let variables ← n.strings k.variables
  let build := fun prefix_ (found : List String) => found.map fun s => prefix_++objc s
  return (plain++build "_OBJC_CLASS_$_" classes++build "_OBJC_METACLASS_$_" classes++
      build "_OBJC_EHTYPE_$_" types++build "_OBJC_IVAR_$_" variables).map (⟨·,false,false⟩)++
    (← n.strings k.weak).map (⟨·,true,false⟩)++threads.map (⟨·,false,true⟩)

/-- The names in versions 1 to 4. -/
def names (n : Node) (weak : String) (objc : String → String) : Result (List LibraryExport) :=
  namesOf ⟨"symbols","thread-local-symbols","objc-classes","objc-eh-types","objc-ivars",weak⟩ n objc

/-- An unknown key could change what the stub means. -/
def known (n : Node) (allowed : List String) : Result Unit := do
  for key in ← n.keys do require (allowed.contains key) s!"unknown key {key}"

/-- The platforms that a name in versions 1 to 3 stands for. -/
def stubPlatforms : String → Result (List Nat)
  | "zippered" => return [1,6]
  | "macosx" => return [1]
  | "iosmac" => return [6]
  | s => match platformNames.lookup s with
    | some id => return [id]
    | none => throw s!"unknown platform {s}"

/-- These versions never name simulators, which only these architectures used. -/
def stubPlatform (arch : String) (p : Nat) : Nat := if ["i386","x86_64","x86_64h"].contains arch && 2 ≤ p && p ≤ 4 then p+5 else p

/-- The targets that a list of architectures stands for. -/
def readArchs (platforms : List Nat) (n : Node) : Result (List Slice) := do
  require (n.get? "archs").isSome "missing archs"
  let archs ← n.strings "archs"
  require (archs.all (!·.toList.contains '-')) "invalid architecture"
  return archs.flatMap fun arch => platforms.map fun p => (arch,stubPlatform arch p)

/-- An entry of versions 1 to 3 has names, libraries and clients. -/
def oldEntry (v : Nat) (platforms : List Nat) (e : Node) : Result (For LibraryExport × For String × For String) := do
  let clients := if v == 1 then "allowed-clients" else "allowable-clients"
  known e (["archs","re-exports",clients,"symbols","objc-classes","objc-ivars","weak-def-symbols","thread-local-symbols"]++
    (if v == 3 then ["objc-eh-types"] else []))
  let targets ← readArchs platforms e
  return (⟨some targets,← names e "weak-def-symbols" (bare v)⟩,⟨some targets,← e.strings "re-exports"⟩,⟨some targets,← e.strings clients⟩)

/-- Versions 1 to 3 list architectures, and one platform for the whole file. -/
def readOld (v : Nat) (n : Node) : Result Stub := do
  known n (["archs","platform","install-name","current-version","compatibility-version","exports","objc-constraint"]++
    (if v ≥ 2 then ["uuids","flags","parent-umbrella","undefineds"] else [])++
    (if v ≤ 2 then ["swift-version"] else ["swift-abi-version"]))
  let some platform := n.get? "platform" | throw "missing platform"
  let platforms ← stubPlatforms (← platform.string "platform")
  let entries ← (← n.items "exports").mapM (oldEntry v platforms)
  let some install := n.get? "install-name" | throw "missing install-name"
  let umbrella ← match n.get? "parent-umbrella" with
    | none | some (.text "") => pure []
    | some u => pure [⟨none,[← u.string "parent-umbrella"]⟩]
  return {
    installName := ← install.string "install-name", current := ← version n "current-version"
    compatibility := ← version n "compatibility-version", targets := (← readArchs platforms n).map (·,0)
    exports := entries.map (·.1), reexports := entries.map (·.2.1), clients := entries.map (·.2.2), umbrella }

def readTargets (n : Node) : Result (Option (List Slice)) := do
  if (n.get? "targets").isNone then return none
  return some (← (← n.strings "targets").mapM readTarget)

/-- The entries of one list, each with the targets it is for. -/
def entries (n : Node) (key items : String) (allowed : List String) : Result (List (For String)) := do
  (← n.items key).mapM fun e => do
    unless allowed.isEmpty do known e allowed
    return ⟨← readTargets e,← e.strings items⟩

/-- Version 4 gives each entry its targets. -/
def readFour (n : Node) : Result Stub := do
  known n ["tbd-version","targets","uuids","flags","install-name","current-version","compatibility-version",
    "swift-abi-version","parent-umbrella","allowable-clients","reexported-libraries","exports","reexports","undefineds"]
  let exports ← (← ["exports","reexports"].mapM n.items).flatten.mapM fun e => do
    known e ["targets","symbols","objc-classes","objc-eh-types","objc-ivars","weak-symbols","thread-local-symbols"]
    return ⟨← readTargets e,← names e "weak-symbols" id⟩
  let some install := n.get? "install-name" | throw "missing install-name"
  let some targets ← readTargets n | throw "missing targets"
  let umbrella ← (← n.items "parent-umbrella").mapM fun e => do
    known e ["targets","umbrella"]
    let some u := e.get? "umbrella" | throw "missing umbrella"
    return ⟨← readTargets e,[← u.string "umbrella"]⟩
  return {
    installName := ← install.string "install-name", current := ← version n "current-version"
    compatibility := ← version n "compatibility-version", targets := targets.map (·,0), exports, umbrella
    reexports := ← entries n "reexported-libraries" "libraries" ["targets","libraries"]
    clients := ← entries n "allowable-clients" "clients" ["targets","clients"] }

/-- Version 5 allows keys that are not known, and says what holds for every
target by leaving the targets out. -/
def readFive (n : Node) : Result Stub := do
  let first := fun key item => do
    let some e := (← n.items key).head? | return none
    let some v := e.get? item | return none
    return some (← v.string item)
  let version := fun key => do
    match ← first key "version" with
    | some v => readVersion v
    | none => return 0x10000
  let some installName ← first "install_names" "name" | throw "missing install name"
  let targets ← (← n.items "target_info").mapM fun e => do
    let some t := e.get? "target" | throw "missing target"
    let minimum ← match e.get? "min_deployment" with
      | some v => readVersion (← v.string "min_deployment")
      | none => pure 0
    return (← readTarget (← t.string "target"),minimum)
  let exports ← (← ["exported_symbols","reexported_symbols"].mapM n.items).flatten.mapM fun e => do
    let sets := ["data","text"].filterMap e.get?
    return ⟨← readTargets e,(← sets.mapM (namesOf ⟨"global","thread_local","objc_class","objc_eh_type","objc_ivar","weak"⟩ · id)).flatten⟩
  let umbrella ← (← n.items "parent_umbrellas").mapM fun e => do
    let some u := e.get? "umbrella" | throw "missing umbrella"
    return ⟨← readTargets e,[← u.string "umbrella"]⟩
  return {
    installName, current := ← version "current_versions", compatibility := ← version "compatibility_versions"
    targets, exports, umbrella, reexports := ← entries n "reexported_libraries" "names" []
    runpaths := ← entries n "rpaths" "paths" [], clients := ← entries n "allowable_clients" "clients" [] }

/-- These libraries serve programs for platforms that they do not list. -/
def anyPlatform : List String := [
  "/usr/lib/system/libsystem_kernel.dylib","/usr/lib/system/libsystem_platform.dylib",
  "/usr/lib/system/libsystem_pthread.dylib"]

/-- The architectures whose names a program can use. LLD lets those of one
family stand in for each other, name by name. -/
def family : Arch → List String
  | .x64 => ["x86_64","x86_64h"]
  | .arm64 | .arm64e => ["arm64","arm64e","arm64e.x1"]

/-- Everything that holds for a slice that `wanted` accepts. -/
def pick (wanted : Slice → Bool) (xs : List (For α)) : List α :=
  (xs.filter fun x => x.targets.all (·.any wanted)).flatMap (·.items)

/-- The items without repeats, which entries for several architectures cause. -/
def distinct [BEq α] [Hashable α] (xs : List α) : List α := Id.run do
  let mut seen : Std.HashSet α := {}
  let mut out := []
  for x in xs do
    if !seen.contains x then
      seen := seen.insert x
      out := x :: out
  return out.reverse

/-- Whether `s` has something for a slice that a link for `want` can use. For Mac Catalyst, that includes what is for
macOS, but not in the first library of a file that the command names. -/
def Stub.runs (want : Wanted) (implicit : Bool) (s : Stub) (t : Slice) : Bool :=
  (family want.arch).contains t.1 &&
    (t.2 == want.platform || implicit && want.platform == 6 && t.2 == 1 || anyPlatform.contains s.installName)

/-- What a stub says about one target, if it has it. Linkers sort the libraries that it passes on. Clients of one
target may link the library for every target. -/
def Stub.choose (path : String) (want : Wanted) (implicit : Bool) (s : Stub) : Option Library :=
  let runs := s.runs want implicit
  let mine := s.targets.filter (runs ·.1)
  if mine.isEmpty then none
  else
    let versions := (s.targets.filter ((family want.arch).contains ·.1.1)).map fun t => (t.1.2,t.2)
    some {
      path, installName := s.installName, current := s.current, compatibility := s.compatibility
      platforms := (distinct versions).map fun (id,minimum) => ⟨id,minimum,0⟩
      exports := (distinct (pick runs s.exports)).toArray, reexports := (distinct (pick runs s.reexports)).mergeSort fun a b => decide (a ≤ b)
      runpaths := distinct (pick runs s.runpaths), clients := distinct ((s.clients.filter fun x => x.targets.all (!·.isEmpty)).flatMap (·.items))
      umbrella := (pick runs s.umbrella).head?, deadStrippable := false }

/-- The first character that isn't a space. -/
def opening (b : ByteArray) : Char := ((b.data.toList.map fun c => Char.ofNat c.toNat).dropWhile Char.isWhitespace).headD '\x00'

/-- What the document with this tag describes. -/
def readTagged : String × Node → Result Stub
  | ("",n) | ("!tapi-tbd-v1",n) => readOld 1 n
  | ("!tapi-tbd-v2",n) => readOld 2 n
  | ("!tapi-tbd-v3",n) => readOld 3 n
  | ("!tapi-tbd",n) => do
    let some (.text "4") := n.get? "tbd-version" | throw "expected version 4 of a stub"
    readFour n
  | (tag,_) => throw s!"unknown kind of stub {tag}"

/-- What a JSON stub describes. -/
def readTree (tree : Lean.Json) : Result (List Stub) := do
  require (match tree.getObjValD "tapi_tbd_version" with | .num n => n == 5 | _ => false) "expected version 5 of a JSON stub"
  let root ← ofJson 16 tree
  let some main := root.get? "main_library" | throw "missing main_library"
  (main :: (← root.items "libraries")).mapM readFive

def readStubs (b : ByteArray) : Result (List Stub) := do
  if opening b == '{' then
    let some text := String.fromUTF8? b | throw "JSON is not UTF-8"
    readTree (← Lean.Json.parse text)
  else (← readDocuments b).mapM readTagged

/-- Whether a file looks like a stub: JSON, a comment or a YAML document. -/
def isStub (b : ByteArray) : Bool :=
  let c := opening b
  c == '{' || c == '#' || spell (b.extract 0 3) == "---"

end Read

/-- The library that a `.tbd` file describes, followed by the libraries
that later documents describe for the same target. -/
def Library.readStub (path : String) (want : Wanted) (b : ByteArray) (implicit : Bool := false) : Result (Array Library) := label path do
  let main :: others ← readStubs b | throw "empty stub"
  let some main := main.choose path want implicit
    | throw s!"{main.installName} is not for {archName want.arch} on platform {want.platform}"
  return #[main]++(others.filterMap (·.choose path want true)).toArray

end MachoLink
