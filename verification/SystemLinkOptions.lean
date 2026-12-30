import SystemLinkMachine
import LinkReferenceDynamicVersionScript
import SystemLinkScriptRead

/-! The settings of a link that involves a dynamic loader or a program
which relocates itself. LinkReferenceSystem reads them from a job. -/
namespace SystemLink

inductive Output where
  | exec | pie | shared
  deriving DecidableEq, Repr

/-- Position independent output is rebased by the loader. -/
def Output.pic : Output → Bool
  | .exec => false
  | _ => true

inductive Symbolic where
  | none | functions | all | nonWeak | nonWeakFunctions
  deriving DecidableEq, Repr

/-- Patterns with a version for each name that they match. The other
symbol lists have the same syntax without versions. -/
abbrev VersionScript := LinkReference.Dynamic.VersionScript

/-- `--defsym`: a number, or another symbol with an offset. -/
structure Definition where
  name : String
  target : Option String
  value : Int
  deriving Repr, Inhabited

inductive Orphans where
  | place | warn | refuse | discard
  deriving DecidableEq, Repr, Inhabited

/-- By name, or the largest alignment first. -/
inductive SortKey where
  | name | alignment
  deriving DecidableEq, Repr

/-- How the parts of the image lie in memory. -/
inductive Magic where
  /-- Parts with different permissions have pages of their own. The headers are loaded. -/
  | demand
  /-- `-n`: the image has no headers and no padding in the file. Data is on another page than code. -/
  | nmagic
  /-- `-N`: data follows the code directly, and code is writable. -/
  | omagic
  deriving DecidableEq, Repr, Inhabited

structure Options where
  /-- No shared library can join. -/
  fixed : Bool := false
  /-- Search archives and optional libraries in LLD's order, and collect sections by its rules. -/
  lazy : Bool := false
  /-- The path of each object of the command and its archives, in their order, and whether only a reference
  loads it. For a comparison in LLD's mode. -/
  inputs : List (String × Bool) := []
  /-- More names to look for in archives, which section collection does not keep. -/
  pulled : List String := []
  machine : Machine := .x86
  output : String := "a.out"
  kind : Output := .exec
  interp : Option String := none
  soname : Option String := none
  entry : Option String := none
  /-- Whether the entry has to be found, unlike one that a script names
  for a shared object. -/
  needsEntry : Bool := true
  init : String := "_init"
  fini : String := "_fini"
  undefined : List String := []
  runpaths : List String := []
  newTags : Bool := true
  now : Bool := false
  relro : Bool := true
  /-- Whether the command asks for that, instead of leaving it to the default. -/
  protect : Bool := false
  relr : Bool := false
  gnuHash : Bool := true
  sysvHash : Bool := true
  frameHeader : Bool := false
  /-- Bytes to reserve for the build ID. -/
  buildId : Option Nat := none
  gc : Bool := false
  /-- Avoid erratum 843419 of the Cortex-A53. -/
  erratum : Bool := false
  exportDynamic : Bool := false
  /-- Section collection keeps every definition that other modules could use, even in a static program. -/
  keepExported : Bool := false
  symbolic : Symbolic := .none
  defs : Bool := false
  versions : VersionScript := {}
  /-- Names that an executable exports, and that a shared object leaves
  open to interposition under -Bsymbolic. -/
  patterns : List LinkReference.Dynamic.VersionPattern := []
  exportData : Bool := false
  /-- The command has `-Bsymbolic` and follows LLD, which then marks a library even if a list leaves names open. -/
  marked : Bool := false
  /-- Each name that the version script spells out must be defined. -/
  versionsDefined : Bool := false
  /-- Whether libraries may keep unresolved references. By default only
  a shared object allows them. -/
  loose : Option Bool := none
  execStack : Bool := false
  pageSize : Nat := 4096
  /-- DT_FLAGS_1 bits and the matching DT_FLAGS ORIGIN bit. -/
  flags1 : Nat := 0
  origin : Bool := false
  /-- A bit of DT_GNU_FLAGS_1: `dlmopen` uses the copy of the library that is there. -/
  lone : Bool := false
  /-- Other tags which name something, such as DT_FILTER. -/
  tags : List (Nat × String) := []
  /-- The size of PT_GNU_STACK. -/
  stack : Nat := 0
  /-- CET properties which hold whatever the inputs say. -/
  forced : Nat := 0
  /-- The address of an executable that cannot move. -/
  base : Option Nat := none
  /-- Addresses that the command gives to output sections, the last one first. Only layouts by a script follow
  them. A comparison without a script checks them in the other file. -/
  starts : List (String × Nat) := []
  magic : Magic := .demand
  /-- `--sort-section`: the order of the input sections in an output section. -/
  order : Option SortKey := none
  copies : Bool := true
  /-- A weak name that nothing defines is null, instead of left to the loader. -/
  weakNull : Bool := false
  /-- PLT entries return to their target, so that the processor cannot mispredict it. Layouts do not follow this. -/
  retpoline : Bool := false
  /-- Keep the first of several definitions. -/
  multiple : Bool := false
  /-- Whether STB_GNU_UNIQUE symbols keep that binding. -/
  unique : Bool := true
  definitions : List Definition := []
  /-- Missing names that count as weak: all, or those listed. -/
  tolerant : Bool := false
  ignored : List String := []
  /-- Print a message for each. -/
  report : Bool := false
  /-- Names which have to be defined. -/
  required : List String := []
  /-- Where sections go, instead of the usual layout. -/
  script : Option Scripted.Source := none
  /-- What to do with a section that the script does not mention. -/
  orphans : Orphans := .place
  deriving Inhabited

/-- The file tells the loader to look for all names in itself first (DT_SYMBOLIC). That would also bind names that a list leaves open, so
GNU ld doesn't write it for such a command. LLD does. -/
def Options.selfFirst (o : Options) : Bool := o.symbolic == .all && (o.marked || !o.exportData && o.patterns.isEmpty)

/-- The loader that GNU ld names on x86-64 if the command does not. Linux has no such file. -/
def nominalLoader := "/lib/ld64.so.1"

/-- A program without a loader. Its startup code relocates it. -/
def Options.alone (o : Options) : Bool := o.kind != .shared && o.interp.isNone

/-- Startup code at a fixed address has no use for a dynamic section. It
finds its relocations between two symbols instead. -/
def Options.static (o : Options) : Bool := o.kind == .exec && o.interp.isNone

/-- The type of the file: 2 at a fixed address, and 3 if it can move. `starts` has the addresses of the loaded segments. If a script or an option
gives a PIE another address than zero, GNU ld fixes it there, but LLD does not. -/
def Options.fileType (o : Options) (starts : List Nat) : Nat := if o.kind == .exec || o.kind == .pie && !o.lazy && !starts.contains 0 then 2 else 3

end SystemLink
