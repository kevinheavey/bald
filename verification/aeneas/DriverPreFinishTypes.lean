import Std

namespace DriverPreFinish

/-- Unix OsString bytes. In particular invalid UTF-8 does not stand for absence. -/
abbrev Bytes := List UInt8
abbrev Env := Option Bytes

/-- The ELF branch tests the sections vector and moves the entire value.
Keep enough information to recognize the default on both sides of the move. -/
structure Balance where
  sectionsEmpty : Bool
  restDefault : Bool
  deriving DecidableEq, Repr

def unbalanced : Balance := ⟨true,true⟩

/-- Live observations at the Ok edge of finish_options, specialized to GNU
Executable(false) with linking enabled. Error payloads are projected to
presence, order requests to tags (see takeElf). -/
structure Columns where
  output : Bytes
  hash : UInt64
  peLink : Bool
  ld64 : Bool
  outputOption : Bool
  emulation : Bool
  format : Bool
  verbose : Bool
  version : Bool
  filterEmpty : Bool
  auxEmpty : Bool
  requested : Bool
  stack : Bool
  heap : Bool
  deferredEmpty : Bool
  order : Nat
  machEmpty : Bool
  pending : Balance
  installed : Balance
  profile : Bool
  deriving DecidableEq, Repr

inductive Failure where
  | filter | auxiliary | incremental | size | deferred | elf | macho
  deriving DecidableEq, Repr

/-- Only supported no-reader order paths can reach next. Error means a
returned Err at the cleanup edge. Outer Option.none is outside the slice. -/
inductive Exit where
  | next (state : Columns)
  | error (cause : Failure)
  deriving DecidableEq, Repr

end DriverPreFinish
