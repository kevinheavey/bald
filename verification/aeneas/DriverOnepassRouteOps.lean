import Std

/-! Data observed by driver_onepass_route.py. A is an arbitrary identity
for an object or an opaque operand (storage, hook, name, etc.). The object
projection supplies field 7's Origin word 0. No equality or uniqueness of
the identities is needed. Keep the original loaded slice, including order
and duplicates, at both call sites. -/
namespace DriverOnepassRoute

inductive LoadedFile (A : Type) where
  | eager (object : A)
  | member (unit : A) (bytes : Nat) (archive : UInt32)
  | dso (library : A)
  deriving DecidableEq, Repr

inductive ExtractionView (A : Type) where
  | object (file : A)
  | summary (isLazy : Bool)
  | dso
  deriving DecidableEq, Repr

/-- The fields passed through the Roots update in the selector closure.
The two slices of names have different uses, even for GNU. -/
structure Roots (A : Type) where
  excludedLibraries : List String
  expressions : Option A
  undefined : List A
  definitions : List (A × Nat × Bool)
  forced : List A
  wrap : List String
  lto : A
  ldLld : Bool
  recordLoadOrder : Bool
  keepCommons : Bool
  skipBackward : Bool
  skipBackwardFromDsos : Bool
  deriving DecidableEq, Repr

abbrev Globs := Option (List String × Nat)

/-- Argument order of select_live_inputs. why identifies the mutable
report vector. catalog is the optional demand catalog slot. -/
structure Inputs (A : Type) where
  par : A
  storage : A
  files : List (LoadedFile A)
  roots : Roots A
  pre : Option A
  onParsed : Option A
  why : Option A
  catalog : Option A
  globs : Globs
  deriving DecidableEq, Repr

/-- Cut at the first call outside the slice. The two early None paths
are distinguishable even when their return values agree. -/
inductive Select where
  | skipped
  | scanned
  | eligible
  deriving DecidableEq, Repr

inductive Route (A : Type) where
  | outside
  | session
  | pipeline
  | onepass
  | engine (simple : Bool) (step : Select) (input : Inputs A) (whyAfterTake : Option A)
  deriving DecidableEq, Repr

/-- Relevant PreparationOptions.roots and reports fields. -/
structure Options (A : Type) where
  excludedLibraries : List String := []
  expressions : Option A := none
  undefined : List A := []
  definitions : List (A × Nat × Bool) := []
  patterns : List String := []
  extractOnly : List A := []
  wrap : List String := []
  lto : A
  ldLld : Bool := false
  recordLoadOrder : Bool := false
  keepCommons : Bool := false
  skipBackward : Bool := false
  skipBackwardFromDsos : Bool := false
  whyExtract : Option A := none
  linkMap : Bool := false
  reportLld : Bool := false
  backrefs : Option A := none

end DriverOnepassRoute
