import DriverDriverSelect
import DriverDriverEmulationWords

namespace DriverDriverSelect
open Aeneas Aeneas.Std Result bald_args_types
open bald_args_types.bald_args_spelling bald_args_types.bald_driver_options
open bald_args_types.bald_args_pe_gnu
section Universal
variable {σ : Type} [bald_args_types.Foreign σ]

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

/-- The suffix comparison on ld.lld cannot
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

open LinkReference.Equivalence.DriverDriverEmulation
  (QuietAt quietAt retainedAt NoM Ending unix_bfd unix_lld)
attribute [local implicit_reducible] Str

def command := Slice.from [toStr "-static", toStr "a.o"] (by scalar_tac)

private theorem noSwitch (origin : ProgramDriver) :
    ∀ w ∈ command.val, QuietAt origin w := by
  intro w m
  simp only [command, Slice.from_val, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl <;> apply quietAt
  all_goals first | unfold NoM; decide +kernel | unfold Ending; decide +kernel | intro; decide +kernel

private def setting : Emulation → Str
  | .Other => toStr "elf_x86_64"
  | .I386Pe => toStr "i386pe"
  | .I386Pep => toStr "i386pep"
  | .Pe => toStr "arm64pe"

variable {σ : Type} [bald_args_types.Foreign σ]

private theorem configured (origin : ProgramDriver) (s : Str) (em : Emulation) :
    emulation origin (some s.val) command false (some (setting em)) = ok em := by
  have strip : core.str.Str.strip_prefix core.str.pattern.PatternStr (setting em) (toStr "gld") =
      ok none := by
    simp [core.str.Str.strip_prefix,core.str.pattern.width]
    cases em <;> decide +kernel
  have named : Emulation.named (setting em) = ok em := by
    cases em <;> simp only [Emulation.named,setting,scan.pe_emulation,LiteralText.same] <;> simp
  simp [emulation,strip,lift,core.option.Option.unwrap_or,named,retainedAt (noSwitch origin)]

/-- Real environment settings witness every emulation for both programs
on the original command. With no environment GNU chooses Other. -/
theorem inhabited_launch (em : Emulation) :
    UnixName bfd ∧ UnixName lld ∧
    emulation .Gnu (some bfd.val) command false none = ok .Other ∧
    ∃ env, emulation .Gnu (some bfd.val) command false env = ok em ∧
      emulation .Elf (some lld.val) command false env = ok em :=
  ⟨unix_bfd,unix_lld,
    (LinkReference.Equivalence.DriverDriverEmulation.ordinary (args := command) (noSwitch .Gnu)).1,
    some (setting em),configured _ _ _,configured _ _ _⟩

#print axioms pe_launch
#print axioms changed_launch
#print axioms inhabited_launch
end DriverDriverSelect
