import DriverDriverSelect
import DriverGnuDomain

/-! Observations at the call to ParserDriver::select, before emulation
detection. The program and slice use the args-types extraction's types.
Diagnostics and the rejected-inputs slot are opaque, carried by identity.
The environment trace distinguishes skipping the lookup from no value. -/
namespace LinkReference.Equivalence.DriverNativeArgv
open Aeneas Aeneas.Std

structure Parse where
  active : Bool
  tokens : List (Nat × Nat)
  consumed : Nat

/-- One prepare_word call with the end address of that same word.
No contract on it is needed for a non-native argv. -/
abbrev Word := Parse → Str → Str × Parse

abbrev Program := Option bald_args_types.std.ffi.os_str.OsStr
abbrev LinkInfo (ρ : Type) := Option (Bool × Option String × ρ)

structure Cut (δ ρ : Type) where
  program : Program
  argv : Slice Str
  defaultPe : Bool
  emulation : Option Str
  named : Bool
  reads : List String
  native : Parse
  diagnostics : δ
  linking : Bool
  probe : Option Bool
  banner : Option (Option String)
  rejected : Option ρ

end LinkReference.Equivalence.DriverNativeArgv
