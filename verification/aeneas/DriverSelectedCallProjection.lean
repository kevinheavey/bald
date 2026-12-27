import DriverDriverEmulationJoin
open Aeneas Aeneas.Std Result DriverDriverSelect
/-! The selector and the operand projection use different extractions of
ParserDriver. Check constructor transport on every driver and both bits. -/
namespace LinkReference.Equivalence.DriverSelectedCall
set_option maxHeartbeats 2000000

def projectParser : bald_args_types.bald_args_pe_gnu.ParserDriver → bald_args_pe_gnu.ParserDriver
  | .Native => .Native
  | .Gnu => .Gnu
  | .Ld => .Ld
  | .Elf x => .Elf x
  | .GnuPe .Unspecified => .GnuPe .Unspecified
  | .GnuPe .I386 => .GnuPe .I386
  | .GnuPe .Amd64 => .GnuPe .Amd64
  | .Coff x => .Coff x
  | .Macho x y => .Macho x y
  | .Mingw => .Mingw

theorem samePe (e : bald_args_types.bald_args_pe_gnu.Emulation) :
    e.is_pe = (projectEmulation e).is_pe := by
  cases e <;> rfl

theorem sameOf (d : bald_args_types.bald_driver_options.Driver)
    (e : bald_args_types.bald_args_pe_gnu.Emulation) (bfd lld : Bool) :
    (do let y ← bald_args_types.bald_args_pe_gnu.ParserDriver.of d e bfd lld
        ok (projectParser y)) =
      bald_args_pe_gnu.ParserDriver.of (projectDriver d) (projectEmulation e) bfd lld := by
  have run : ∃ pe, (projectEmulation e).is_pe = ok pe := by
    cases e <;> simp [projectEmulation, bald_args_pe_gnu.Emulation.is_pe,
      core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
      bald_args_pe_gnu.Emulation.Insts.CoreCmpPartialEqEmulation.eq]
  obtain ⟨pe,run⟩ := run
  simp only [bald_args_types.bald_args_pe_gnu.ParserDriver.of,
    bald_args_pe_gnu.ParserDriver.of,samePe,run,bind_ok]
  cases d <;> cases e <;> simp [projectDriver,projectEmulation,projectParser]

open DriverGnuDomain (Domain)
open DriverDriverEmulation (Word bfd joined)
open DriverProductionCommand (flags)
open bald_args_types.bald_driver_options (ProgramDriver)
open bald_args_types.bald_args_pe_gnu (ParserDriver)

variable {σ : Type} [bald_args_types.Foreign σ]

/-- The same select result supplies the frame driver and the parser
queries. The tuple in flags is taken from the reached call to of. -/
theorem selection {disk : CoreLink.Files} {args : List String} {line : Slice Str}
    (h : Domain disk args) (words : List.Forall₂ Word line.val args) :
    ∃ chosen driver em named macho,
      ProgramDriver.for_program (some bfd) = ok .Gnu ∧
      ParserDriver.select (some bfd) line false none = ok chosen ∧
      chosen = .Gnu ∧
      projectParser chosen = .Gnu ∧
      bald_args_pe_gnu.ParserDriver.of driver em named macho = ok (projectParser chosen) ∧
      (driver, em, named, macho) = (.Gnu, .Other, true, false) ∧
      flags driver em named macho = ok (false, true) := by
  obtain ⟨_,_,origin,_,run,_,em,driver,named,macho,_,_,_,_,_,_,_,route,tuple,_,bits,_⟩ :=
    joined h words
  refine ⟨.Gnu, projectDriver driver, projectEmulation em, named, macho, origin, run, rfl,
    rfl, ?_, tuple, bits⟩
  rw [← sameOf, ← route, run, bind_ok]

#print axioms samePe
#print axioms sameOf
#print axioms selection
end LinkReference.Equivalence.DriverSelectedCall
