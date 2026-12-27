import ArgsTypes

namespace DriverDriverSelectCases
open Aeneas Aeneas.Std Result bald_args_types
open bald_args_types.bald_args_pe_gnu bald_args_types.bald_args_spelling

local instance : bald_args_types.Foreign Unit where
  function0 _ := fail .panic
  function1 _ _ := fail .panic
  function2 _ := fail .panic
  function3 _ _ := fail .panic
  function4 _ _ := fail .panic

def BfdEmulationDefault : Option Bool :=
  match (emulation .Gnu (some (Slice.val (toStr "ld.bfd"))) (Slice.new _) false none).match with
  | .ok .Other => some false
  | .ok .Pe => some true
  | _ => none

def DriverSelectSuffix := match (program.name (some (toStr "ld.bfd").val)).match with
  | .ok (some s) => s.val.length == 6
  | _ => false

def DriverSelectGrammar := match (ParserDriver.select (some (toStr "ld.bfd").val)
    (Slice.from [toStr "-static", toStr "a.o"] (by scalar_tac)) false none).match with
  | .ok .Gnu => true
  | _ => false

-- At ld.lld the -ld.bfd suffix comparison is false. ELF preserves the
-- bit that GNU discards, so it observes a reversal at the call site.
def DriverSelectRoute := match (ParserDriver.select (some (toStr "ld.lld").val)
    (Slice.new Str) false none).match with
  | .ok (.Elf false) => true
  | _ => false

end DriverDriverSelectCases
