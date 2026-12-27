import DriverDriverSelect

namespace DriverDriverSelect
open Aeneas Aeneas.Std Result bald_args_types
open bald_args_types.bald_args_spelling bald_args_types.bald_driver_options
open bald_args_types.bald_args_pe_gnu
section Universal
variable {σ : Type} [Foreign σ] [Calls σ]

theorem pe_launch (os : UnixName bfd) (argv : Slice Str) (defaultPe : Bool) (env : Option Str)
    (pe : emulation .Gnu (some bfd.val) argv defaultPe env = ok .I386Pe) :
    ParserDriver.select (some bfd.val) argv defaultPe env = ok (.GnuPe .I386) := by
  have yes : Emulation.is_pe .I386Pe = ok true := by
    simp [Emulation.is_pe, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      Emulation.Insts.CoreCmpPartialEqEmulation.eq, Discriminant.read_discriminant,
      Emulation.read_discriminant]
  have scan : scan.selected_driver .Gnu argv true = ok .GnuPe := by
    simp [scan.selected_driver, ProgramDriver.grammar, Driver.Insts.CoreCmpPartialEqDriver.eq,
      Discriminant.read_discriminant, Driver.read_discriminant]
  simp only [routing, origin_bfd os, bind_ok, pe, yes, scan, flag_bfd os, not_macho,
    ParserDriver.of]

/-- Even a failing or diverging external suffix comparison on ld.lld cannot
produce GNU. The emulation premise uses the changed origin and program. -/
theorem changed_launch (os : UnixName lld) (argv : Slice Str) (defaultPe : Bool) (env : Option Str)
    (ordinary : emulation .Elf (some lld.val) argv defaultPe env = ok .Other) :
    ProgramDriver.for_program (some lld.val) = ok .Elf ∧
    scan.selected_driver .Elf argv false = ok .Elf ∧
    ParserDriver.select (some lld.val) argv defaultPe env ≠ ok .Gnu := by
  have origin : ProgramDriver.for_program (some lld.val) = ok .Elf := by
    simp [ProgramDriver.for_program, flavor_lld os]
  have scan : scan.selected_driver .Elf argv false = ok .Elf := by
    simp [scan.selected_driver, ProgramDriver.grammar, Driver.Insts.CoreCmpPartialEqDriver.eq,
      Discriminant.read_discriminant, Driver.read_discriminant]
  refine ⟨origin, scan, ?_⟩
  simp only [routing, origin, bind_ok, ordinary, (non_pe .Other).mpr rfl, scan]
  cases core.option.Option.is_some_and P.Insts.CoreOpsFunctionFnOnceTupleShared0OsStrBool
      (some lld.val) names_ld_bfd using Result.cases <;>
    simp [ProgramDriver.Insts.CoreCmpPartialEqProgramDriver.eq, Discriminant.read_discriminant,
      ProgramDriver.read_discriminant, ParserDriver.of, (non_pe .Other).mpr rfl]

end Universal
section Witness
local instance : Foreign Unit := ⟨⟩

/-- Only for satisfiability. The two calls bypassed by GNU may fail. -/
private abbrev exampleCalls (em : Emulation) : Calls Unit where
  function0 s := do let v ← std.ffi.os_str.OsStr.as_encoded_bytes s; ok (some v)
  function1 p := ok (some p)
  function2 _ := fail .panic
  function3 _ _ := fail .panic
  function4 _ _ _ _ _ := ok em

def command := Slice.from [toStr "-static", toStr "a.o"] (by scalar_tac)

theorem inhabited_launch (em : Emulation) :
    letI := exampleCalls em
    UnixName bfd ∧ UnixName lld ∧
    emulation .Gnu (some bfd.val) command false none = ok em ∧
    emulation .Elf (some lld.val) command false none = ok em := by
  let := exampleCalls em
  have bare (s : Str) : UnixName s := by
    refine ⟨rfl, ?_⟩
    change (do let v ← std.ffi.os_str.OsStr.as_encoded_bytes s.val; ok (some v)) = ok (some (bytes s))
    rw [encoded, bind_ok]
  exact ⟨bare _, bare _, rfl, rfl⟩
end Witness

#print axioms pe_launch
#print axioms changed_launch
#print axioms inhabited_launch
end DriverDriverSelect
