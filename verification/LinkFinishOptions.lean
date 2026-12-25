import LinkEdit

/-! Options about metadata, the same for every kind of output. -/
namespace LinkFinish
open LinkObjects LinkEdit

inductive Strip where
  | nothing | debug | all
  deriving BEq

/-- Local symbols to leave out of `.symtab`. -/
inductive Discard where
  | nothing
  /-- The default: compiler names for parts of mergeable sections. -/
  | merged
  | temporaries | all
  deriving BEq

inductive BuildId where
  | sha1 | md5 | fast | uuid
  | bytes (b : ByteArray)

structure Options where
  strip : Strip := .nothing
  discard : Discard := .merged
  /-- The file with the only names to keep, and those names once it is read. -/
  retain : Option String := none
  retained : Option (Std.HashSet Name) := none
  compress : Bool := false
  buildId : Option BuildId := none
  /-- The contents of the note about the package. -/
  package : Option ByteArray := none
  /-- The version of the names that the sections `.exports` list, which the link then leaves out. -/
  exports : Option String := none
  wrap : List Name := []
  /-- Also wrap references in the file that defines the name, as LLD does. -/
  wrapOwn : Bool := false
  /-- For LLD, whether an undefined name such as `__wrap_foo` is strong. That depends on `foo`. -/
  wrapBinds : List (Name × Bool) := []
  /-- Archive names without a directory, or `ALL`. -/
  excludeLibs : List String := []
  /-- The file for the link map. `-` stands for standard output. -/
  map : Option String := none
  relocatable : Bool := false
  /-- Give COMMON symbols storage even in relocatable output. -/
  commons : Bool := false
  /-- For `-r`: turn the sections of groups into ordinary ones. -/
  dissolve : Bool := false
  /-- For `-r`: give each input section that no default script names its own output section. -/
  orphans : Bool := false
  /-- For `-r`: the same for each section whose name matches a pattern. -/
  apart : List String := []
  emitRelocs : Bool := false
  /-- Identical code folding, with `true` for `all` and `false` for `safe`. -/
  icf : Option Bool := none
  keepUnique : List Name := []
  printFolds : Bool := false
  /-- Forget what only the writer of a file needs from the inputs. A comparison writes nothing. -/
  loadedOnly : Bool := false

/-- The bytes of a build ID. GNU ld skips `-` and `:` between them. -/
def hexPairs : List Char → Option (List UInt8)
  | [] => some []
  | c::cs =>
    if c == '-' || c == ':' then hexPairs cs else match cs with
    | [] => none
    | d::cs =>
      let (high,low) := ("0123456789abcdef".toList.idxOf c.toLower,"0123456789abcdef".toList.idxOf d.toLower)
      if high == 16 || low == 16 then none else (hexPairs cs).map ((16*high+low).toUInt8 :: ·)

def hexBytes (s : String) : ResultOf ByteArray :=
  match hexPairs s.toList with
  | none => throw "expected whole bytes in hexadecimal for --build-id"
  | some [] => throw "expected at least one byte for --build-id"
  | some bytes => return ⟨bytes.toArray⟩

def readBuildId (style : String) : ResultOf (Option BuildId) :=
  match style with
  | "none" => return none
  | "sha1" | "tree" => return some .sha1
  | "md5" => return some .md5
  | "fast" => return some .fast
  | "uuid" => return some .uuid
  | _ =>
    if style.startsWith "0x" then return some (.bytes (← hexBytes (style.drop 2).toString))
    else throw s!"unknown --build-id style {style}"

/-- GNU ld and LLD accept `0x` but not `0X`. -/
example : (readBuildId "0xAB").isOk ∧ !(readBuildId "0XAB").isOk := by decide +kernel
example : (readBuildId "0x-12:34-").isOk ∧ !(readBuildId "0x1-234").isOk := by decide +kernel

def compression (style : String) : ResultOf Bool :=
  match style with
  | "none" => return false
  | "zlib" | "zlib-gabi" => return true
  | "zlib-gnu" => throw "--compress-debug-sections=zlib-gnu uses the obsolete .zdebug format, use zlib"
  | "zstd" => throw "zstd compression is unsupported, use --compress-debug-sections=zlib"
  | _ => throw s!"unknown --compress-debug-sections style {style}"

/-- Kept records name symbols, which this combination drops. Only GNU ld takes it, and keeps some symbols. -/
def Options.nameless (o : Options) : Bool := o.emitRelocs && o.strip == .all && !o.relocatable

/-- Combinations without a meaning. A relocatable output keeps its
relocations in any case. -/
def Options.settle (o : Options) : ResultOf Options := do
  if o.relocatable && o.icf.isSome then throw "-r and --icf may not be used together"
  return {o with emitRelocs := o.emitRelocs && !o.relocatable}

/-- True if the options ask for something other than the default output. -/
def Options.active (o : Options) : Bool :=
  o.strip != .nothing || o.discard != .merged || o.retained.isSome || o.compress || o.buildId.isSome || o.map.isSome || o.emitRelocs || o.icf.isSome

end LinkFinish
