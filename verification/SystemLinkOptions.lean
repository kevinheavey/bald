import LinkReferenceDynamicVersionScript

/-! The settings of a link that involves a dynamic loader or a program
which relocates itself. LinkReferenceSystem reads them from a job. -/
namespace SystemLink

abbrev Result := Except String

def require (test : Bool) (reason : String) : Result Unit :=
  if test then .ok () else .error reason

inductive Output where
  | exec | pie | shared
  deriving DecidableEq, Repr

/-- Position independent output is rebased by the loader. -/
def Output.pic : Output → Bool
  | .exec => false
  | _ => true

inductive Symbolic where
  | none | functions | all
  deriving DecidableEq, Repr

/-- Patterns with a version for each name that they match. A dynamic list
has the same syntax without versions. -/
abbrev VersionScript := LinkReference.Dynamic.VersionScript

structure Options where
  output : String := "a.out"
  kind : Output := .exec
  interp : Option String := none
  soname : Option String := none
  entry : Option String := none
  init : String := "_init"
  fini : String := "_fini"
  undefined : List String := []
  runpaths : List String := []
  newTags : Bool := true
  now : Bool := false
  relro : Bool := true
  relr : Bool := false
  gnuHash : Bool := true
  sysvHash : Bool := true
  frameHeader : Bool := false
  buildId : Bool := false
  gc : Bool := false
  exportDynamic : Bool := false
  symbolic : Symbolic := .none
  defs : Bool := false
  versions : VersionScript := {}
  dynamicList : VersionScript := {}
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
  deriving Inhabited

/-- A program without a loader. Its startup code relocates it. -/
def Options.alone (o : Options) : Bool := o.kind != .shared && o.interp.isNone

/-- Startup code at a fixed address has no use for a dynamic section. It
finds its relocations between two symbols instead. -/
def Options.static (o : Options) : Bool := o.kind == .exec && o.interp.isNone

end SystemLink
