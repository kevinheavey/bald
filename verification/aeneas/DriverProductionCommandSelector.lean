import PeParserMode
import DriverGnuDomain

/-! The final call in ParserDriver::select and the queries that parse_options
uses to construct Before. The catalog starts at of, after selected_driver,
the program name test and emulation detection. -/
namespace LinkReference.Equivalence.DriverProductionCommand
open Aeneas Aeneas.Std Result bald_args_pe_gnu DriverGnuDomain

/-- The GNU branch of the translated selector. Even the two alias bits and
the value passed for emulation drop out once the scan chose Driver::Gnu. -/
theorem selector (em : Emulation) (bfd macho : Bool) :
    ParserDriver.of .Gnu em bfd macho = ok .Gnu ∧
    ParserDriver.grammar .Gnu = ok .Gnu ∧ ParserDriver.is_pe .Gnu = ok false ∧
    ParserDriver.elf_lld_syntax .Gnu = ok false ∧ ParserDriver.lld_semantics .Gnu = ok false ∧
    ParserDriver.script_search .Gnu = ok .ParsedDirectories := by
  refine ⟨?_,rfl,rfl,rfl,rfl,rfl⟩
  cases em <;> simp [ParserDriver.of,Emulation.is_pe,core.cmp.PartialEq.ne.trait_default,
    core.cmp.PartialEq.ne.default,
    Emulation.Insts.CoreCmpPartialEqEmulation.eq]

/-- Project the two parser flags at the same argv as the reference selection.
The driver argument of of is the unextracted scan boundary. -/
def flags (driver : bald_driver_options.Driver) (em : Emulation) (bfd macho : Bool) :
    Result (Bool × Bool) := do
  let mode ← ParserDriver.of driver em bfd macho
  let grammar ← ParserDriver.grammar mode
  let lld ← ParserDriver.lld_semantics mode
  ok (lld,grammar matches .Gnu)

theorem selected {files args} (h : Domain files args) :
    inv.select args = .ok (⟨.bfd,false⟩,args) ∧ flags .Gnu .Other true false = ok (false,true) :=
  ⟨profile h,by simp [flags,(selector ..).1,ParserDriver.grammar,ParserDriver.lld_semantics]⟩

theorem otherDrivers :
    flags .Ld .Other false false = ok (true,false) ∧
    flags .Elf .Other true false = ok (false,false) ∧
    flags .GnuPe .I386Pe true false = ok (false,false) :=
  by
    simp [flags,ParserDriver.of,Emulation.is_pe,core.cmp.PartialEq.ne.trait_default,
      core.cmp.PartialEq.ne.default,
      Emulation.Insts.CoreCmpPartialEqEmulation.eq,ParserDriver.grammar,ParserDriver.lld_semantics]

#print axioms selector
#print axioms selected
#print axioms otherDrivers
end LinkReference.Equivalence.DriverProductionCommand
