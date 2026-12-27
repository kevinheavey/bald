import ArgsTypes

namespace DriverDriverSelectCases
open Aeneas Aeneas.Std Result bald_args_types
open bald_args_types.bald_args_pe_gnu bald_args_types.bald_args_spelling

local instance : Foreign Unit := ⟨⟩
local instance : Calls Unit where
  function0 s := do let v ← std.ffi.os_str.OsStr.as_encoded_bytes s; ok (some v)
  function1 p := ok (some p)
  function2 _ := fail .panic
  function3 _ _ := ok false
  function4 _ _ _ _ _ := ok .Other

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
