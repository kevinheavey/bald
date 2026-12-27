import DriverDriverSelectName

namespace DriverDriverSelect
open Aeneas Aeneas.Std Result bald_args_types
open bald_args_types.bald_args_spelling bald_args_types.bald_driver_options
open bald_args_types.bald_args_pe_gnu
variable {σ : Type} [bald_args_types.Foreign σ]
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem origin_bfd (os : UnixName bfd) :
    ProgramDriver.for_program (some bfd.val) = ok .Gnu := by
  simp [ProgramDriver.for_program, flavor_bfd os, name_bfd os,
    core.option.Option.unwrap_or, lift]
  simp [bfd, core.str.Str.eq_ignore_ascii_case]

theorem flag_bfd (os : UnixName bfd) :
    core.option.Option.is_some_and P.Insts.CoreOpsFunctionFnOnceTupleShared0OsStrBool
      (some bfd.val) names_ld_bfd = ok true := by
  simp [P.Insts.CoreOpsFunctionFnOnceTupleShared0OsStrBool.call_once, names_ld_bfd,
    name_bfd os, names_ld_bfd.closure.Insts.CoreOpsFunctionFnOnceTupleShared1StrBool.call_once,
    core.str.Str.eq_ignore_ascii_case]
  simp [bfd]

theorem non_pe (em : Emulation) : Emulation.is_pe em = ok false ↔ em = .Other := by
  cases em <;> simp [Emulation.is_pe, core.cmp.PartialEq.ne.trait_default,
    core.cmp.PartialEq.ne.default, Emulation.Insts.CoreCmpPartialEqEmulation.eq,
    Discriminant.read_discriminant, Emulation.read_discriminant]

theorem grammar_gnu : ProgramDriver.grammar .Gnu false = ok .Gnu := by rfl

theorem scan_gnu (argv : Slice Str) : scan.selected_driver .Gnu argv false = ok .Gnu := by
  rw [scan.selected_driver, grammar_gnu]
  simp [Driver.Insts.CoreCmpPartialEqDriver.eq, Discriminant.read_discriminant, Driver.read_discriminant]

theorem not_macho :
    ProgramDriver.Insts.CoreCmpPartialEqProgramDriver.eq .Gnu .Macho = ok false := by
  simp [ProgramDriver.Insts.CoreCmpPartialEqProgramDriver.eq, Discriminant.read_discriminant,
    ProgramDriver.read_discriminant]

/-- Unfolding certificate before specializing to GNU, where both final flags
are ignored by of. In particular the flags cannot be swapped silently. -/
theorem routing (program : Option std.ffi.os_str.OsStr) (argv : Slice Str)
    (defaultPe : Bool) (env : Option Str) :
    ParserDriver.select program argv defaultPe env = (do
      let origin ← ProgramDriver.for_program program
      let em ← emulation origin program argv defaultPe env
      let pe ← Emulation.is_pe em
      let driver ← scan.selected_driver origin argv pe
      let named ← core.option.Option.is_some_and
        P.Insts.CoreOpsFunctionFnOnceTupleShared0OsStrBool program names_ld_bfd
      let macho ← ProgramDriver.Insts.CoreCmpPartialEqProgramDriver.eq origin .Macho
      ParserDriver.of driver em named macho) := by rfl

theorem selected_bfd (os : UnixName bfd) (argv : Slice Str) (defaultPe : Bool) (env : Option Str)
    (ordinary : emulation .Gnu (some bfd.val) argv defaultPe env = ok .Other) :
    ParserDriver.select (some bfd.val) argv defaultPe env =
      ParserDriver.of .Gnu .Other true false ∧
    ParserDriver.of .Gnu .Other true false = ok .Gnu := by
  constructor
  · simp only [routing, origin_bfd os, bind_ok, ordinary, (non_pe .Other).mpr rfl,
      scan_gnu, flag_bfd os, not_macho]
  · simp [ParserDriver.of, (non_pe .Other).mpr rfl]

#print axioms origin_bfd
#print axioms flag_bfd
#print axioms grammar_gnu
#print axioms non_pe
#print axioms scan_gnu
#print axioms not_macho
#print axioms routing
alias selected := selected_bfd
#print axioms selected_bfd
end DriverDriverSelect
