import DriverDriverSelect
import ArgsPeGnu

/-! The args-types extraction includes foreign crates transitively. Their
enums are separate Lean types from those of the args-pe-gnu extraction
used by DriverProductionCommand.selector. Project by Rust constructor. -/
namespace DriverDriverSelect
open Aeneas Aeneas.Std Result
open bald_args_types (Foreign Calls)
open bald_args_types.bald_driver_options (Driver ProgramDriver)
open bald_args_types.bald_args_pe_gnu (ParserDriver Emulation emulation)
open bald_args_types.bald_args_spelling (names_ld_bfd)

def projectDriver : Driver → bald_args_pe_gnu.bald_driver_options.Driver
  | .Native => .Native
  | .Gnu => .Gnu
  | .Ld => .Ld
  | .GnuPe => .GnuPe
  | .Elf => .Elf
  | .Macho => .Macho
  | .Coff => .Coff
  | .Mingw => .Mingw

def projectEmulation : Emulation → bald_args_pe_gnu.Emulation
  | .Other => .Other
  | .Pe => .Pe
  | .I386Pe => .I386Pe
  | .I386Pep => .I386Pep

/-- Exact reached inputs for DriverProductionCommand.selector and its
flags call, including the original argv at emulation and scan. -/
theorem selector_inputs {σ : Type} [Foreign σ] [Calls σ] (os : UnixName bfd)
    (argv : Slice Str) (defaultPe : Bool) (env : Option Str)
    (ordinary : emulation .Gnu (some bfd.val) argv defaultPe env = ok .Other) :
    ∃ origin em driver named macho,
      ProgramDriver.for_program (some bfd.val) = ok origin ∧
      emulation origin (some bfd.val) argv defaultPe env = ok em ∧
      Emulation.is_pe em = ok false ∧
      ProgramDriver.grammar origin false = ok driver ∧
      bald_args_types.bald_driver_options.scan.selected_driver origin argv false = ok driver ∧
      core.option.Option.is_some_and
        bald_args_types.P.Insts.CoreOpsFunctionFnOnceTupleShared0OsStrBool
        (some bfd.val) names_ld_bfd = ok named ∧
      ProgramDriver.Insts.CoreCmpPartialEqProgramDriver.eq origin .Macho = ok macho ∧
      ParserDriver.select (some bfd.val) argv defaultPe env =
        ParserDriver.of driver em named macho ∧
      ParserDriver.of driver em named macho = ok .Gnu ∧
      (projectDriver driver, projectEmulation em, named, macho) = (.Gnu, .Other, true, false) ∧
      bald_args_pe_gnu.ParserDriver.of (projectDriver driver) (projectEmulation em) named macho =
        ok .Gnu := by
  obtain ⟨route, result⟩ := selected os argv defaultPe env ordinary
  refine ⟨.Gnu, .Other, .Gnu, true, false, origin_bfd os, ordinary, (non_pe _).mpr rfl,
    grammar_gnu, scan_gnu argv, flag_bfd os, not_macho, route, result, rfl, ?_⟩
  simp [projectDriver, projectEmulation, bald_args_pe_gnu.ParserDriver.of,
    bald_args_pe_gnu.Emulation.is_pe, core.cmp.PartialEq.ne.trait_default,
    core.cmp.PartialEq.ne.default, bald_args_pe_gnu.Emulation.Insts.CoreCmpPartialEqEmulation.eq]

#print axioms selector_inputs
end DriverDriverSelect
