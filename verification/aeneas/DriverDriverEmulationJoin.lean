import DriverDriverEmulationDomain
import DriverDriverSelectControls
import DriverProductionCommandSelector

/-! One raw argv, from the full production select call to the two
parser flags. The projections cross the separate catalog extractions
only after the origin, emulation, driver and both bits are known. -/
namespace LinkReference.Equivalence.DriverDriverEmulation
open Aeneas Aeneas.Std Result DriverGnuDomain
open DriverDriverSelect (projectDriver projectEmulation selector_inputs)
open bald_args_types.bald_driver_options (ProgramDriver)
open bald_args_types.bald_args_pe_gnu (ParserDriver emulation)
open DriverProductionCommand (flags selector)

variable {σ : Type} [bald_args_types.Foreign σ]

theorem joined {disk : CoreLink.Files} {args : List String} {line : Slice Str}
    (h : Domain disk args) (texts : List.Forall₂ Word line.val args) :
    inv.select args = .ok (⟨.bfd,false⟩,args) ∧
    (∀ w ∈ line.val, NoM w) ∧
    ProgramDriver.for_program (some bfd) = ok .Gnu ∧
    emulation .Gnu (some bfd) line false none = ok .Other ∧
    ParserDriver.select (some bfd) line false none = ok .Gnu ∧
    ∃ origin em driver named macho,
      ProgramDriver.for_program (some bfd) = ok origin ∧
      emulation origin (some bfd) line false none = ok em ∧
      em.is_pe = ok false ∧
      ProgramDriver.grammar origin false = ok driver ∧
      bald_args_types.bald_driver_options.scan.selected_driver origin line false = ok driver ∧
      core.option.Option.is_some_and
        bald_args_types.P.Insts.CoreOpsFunctionFnOnceTupleShared0OsStrBool
        (some bfd) bald_args_types.bald_args_spelling.names_ld_bfd = ok named ∧
      ProgramDriver.Insts.CoreCmpPartialEqProgramDriver.eq origin .Macho = ok macho ∧
      ParserDriver.select (some bfd) line false none = ParserDriver.of driver em named macho ∧
      (projectDriver driver, projectEmulation em, named, macho) = (.Gnu,.Other,true,false) ∧
      bald_args_pe_gnu.ParserDriver.of (projectDriver driver) (projectEmulation em) named macho =
        ok .Gnu ∧
      flags (projectDriver driver) (projectEmulation em) named macho = ok (false,true) ∧
      bald_args_pe_gnu.ParserDriver.is_pe .Gnu = ok false ∧
      bald_args_pe_gnu.ParserDriver.elf_lld_syntax .Gnu = ok false ∧
      bald_args_pe_gnu.ParserDriver.script_search .Gnu = ok .ParsedDirectories := by
  obtain ⟨noM,ordinaryRun,_⟩ := selectorInput h texts
  obtain ⟨origin,em,driver,named,macho,program,run,pe,grammar,scan,b,m,route,result,tuple,ofRun⟩ :=
    selector_inputs unix_bfd line false none ordinaryRun
  refine ⟨profile h,noM,DriverDriverSelect.origin_bfd unix_bfd,ordinaryRun,route.trans result,
    origin,em,driver,named,macho,program,run,pe,grammar,scan,b,m,route,tuple,ofRun,?_⟩
  obtain ⟨_,g,i,e,l,s⟩ := selector (projectEmulation em) named macho
  exact ⟨by simp [flags,ofRun,g,l],i,e,s⟩

/-- With the identical bytes on both runs, only the environment changes. -/
theorem pcSelection (strip : Bool) :
    ∃ line : Slice Str, List.Forall₂ Word line.val (argv strip ["a.o","b.o"]) ∧
      ParserDriver.select (some bfd) line false none = ok .Gnu ∧
      ParserDriver.select (some bfd) line false (some (toStr "i386pe")) = ok (.GnuPe .I386) := by
  obtain ⟨line,texts,_,normal,pe⟩ := pcPair strip
  obtain ⟨route,result⟩ := DriverDriverSelect.selected unix_bfd line false none normal
  exact ⟨line,texts,route.trans result,DriverDriverSelect.pe_launch unix_bfd line _ _ pe⟩

#print axioms joined
#print axioms pcSelection
end LinkReference.Equivalence.DriverDriverEmulation
