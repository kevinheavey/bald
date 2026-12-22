module
public import CliAnswer.Types
public import CliErrors
public import CliLimit.Funs
@[expose] public section

open Aeneas Aeneas.Std Result
namespace CliAnswer

/- Use the same translated predicates as the parser and the live limit handler. -/
def bald_args_coff_error_limit.pending_for_reply := CliLimit.pending_for_reply
def bald_args_state.CoffLimitSharedAStr.parse := CliLimit.bald_args_state.CoffLimitSharedAStr.parse
def bald_args_pe_options.slash.is_help := bald_args_parser.bald_args_pe_options.slash.is_help

/- The help predicate is a Rust function item with no mutable captures. -/
def P.Insts.CoreOpsFunctionFnOnceTupleShared0StrBool.call_once
    (test : Str → Result Bool) (word : Str) := test word

def P.Insts.CoreOpsFunctionFnMutTupleShared0StrBool.call_mut
    (test : Str → Result Bool) (word : Str) : Result (Bool × (Str → Result Bool)) := do
  let b ← test word
  ok (b, test)

def P.Insts.CoreOpsFunctionFnTupleShared0StrBool.call
    (test : Str → Result Bool) (word : Str) := test word

/-- The parser and driver extractions name the same Rust enum in separate namespaces. -/
def grammar : bald_driver_options.Driver → _root_.bald_driver_options.Driver
  | .Native => .Native
  | .Gnu => .Gnu
  | .Ld => .Ld
  | .GnuPe => .GnuPe
  | .Elf => .Elf
  | .Macho => .Macho
  | .Coff => .Coff
  | .Mingw => .Mingw

def bald_driver_options.scan.Options.new (args : Slice Str) (driver : bald_driver_options.Driver) :=
  _root_.bald_driver_options.scan.Options.new args (grammar driver)

variable {σ : Type} [_root_.bald_driver_options.scan.Arity σ]

def bald_driver_options.scan.Options.Insts.CoreIterTraitsIteratorIteratorPairSharedArgStrSharedASliceSharedArgStr.next :=
  _root_.bald_driver_options.scan.Options.Insts.CoreIterTraitsIteratorIteratorPairSharedArgStrSharedASliceSharedArgStr.next

end CliAnswer
