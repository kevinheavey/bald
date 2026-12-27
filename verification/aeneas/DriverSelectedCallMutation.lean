import DriverSelectedCallProjection

namespace LinkReference.Equivalence.DriverSelectedCall
open Aeneas Aeneas.Std Result DriverDriverSelect bald_args_types
open bald_args_types.bald_driver_options bald_args_types.bald_args_pe_gnu
open bald_args_types.bald_args_spelling

/-- Mutate just the program to ld.lld. Even if emulation succeeds
or the BFD suffix test changes, the selector cannot return GNU. -/
theorem changedProgram {σ : Type} [bald_args_types.Foreign σ] (line : Slice Str) :
    ParserDriver.select (some lld.val) line false none ≠ ok .Gnu := by
  have origin : ProgramDriver.for_program (some lld.val) = ok .Elf := by
    simp [ProgramDriver.for_program, flavor_lld DriverDriverEmulation.unix_lld]
  simp only [routing, origin, bind_ok]
  cases emulation .Elf (some lld.val) line false none using Result.cases <;> simp
  rename_i em
  cases hpe : em.is_pe using Result.cases <;> simp
  rename_i pe
  cases P.Insts.CoreOpsFunctionFnOnceTupleShared0OsStrBool.call_once names_ld_bfd lld.val
      using Result.cases <;> cases pe <;>
    simp [scan.selected_driver, ProgramDriver.grammar, Driver.Insts.CoreCmpPartialEqDriver.eq,
      Driver.read_discriminant, ProgramDriver.Insts.CoreCmpPartialEqProgramDriver.eq,
      Discriminant.read_discriminant, ProgramDriver.read_discriminant, ParserDriver.of, hpe]

#print axioms changedProgram
end LinkReference.Equivalence.DriverSelectedCall
