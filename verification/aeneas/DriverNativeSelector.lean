import DriverNativeArgv
import DriverDriverEmulationJoin

/-! From the two MIR preambles to ParserDriver::select. The grammar and
LLD queries are in the separate args-pe-gnu extraction. Keep the actual
selected parser, its arguments and both query results together. -/
namespace LinkReference.Equivalence.DriverNativeSelector
open Aeneas Aeneas.Std Result DriverGnuDomain DriverNativeArgv
open DriverDriverEmulation (bfd unix_bfd joined)
open DriverDriverSelect (projectDriver projectEmulation)
open bald_args_types.bald_args_pe_gnu (ParserDriver)

/-- The same Rust enum, including the PE table and the alias bits. -/
def project : ParserDriver → bald_args_pe_gnu.ParserDriver
  | .Native => .Native
  | .Gnu => .Gnu
  | .Ld => .Ld
  | .GnuPe .Unspecified => .GnuPe .Unspecified
  | .GnuPe .I386 => .GnuPe .I386
  | .GnuPe .Amd64 => .GnuPe .Amd64
  | .Elf b => .Elf b
  | .Macho pe lld => .Macho pe lld
  | .Coff pe => .Coff pe
  | .Mingw => .Mingw

def parseFlags (parser : ParserDriver) : Result (Bool × Bool) := do
  let grammar ← (project parser).grammar
  let lld ← (project parser).lld_semantics
  ok (lld, grammar matches .Gnu)

/-- Every constructor returned by the selector's final call gives the
flags of the corresponding call in DriverProductionCommand. -/
theorem ofFlags (driver : bald_args_types.bald_driver_options.Driver)
    (em : bald_args_types.bald_args_pe_gnu.Emulation) (named macho : Bool) :
    (do let parser ← ParserDriver.of driver em named macho
        parseFlags parser) =
      DriverProductionCommand.flags (projectDriver driver) (projectEmulation em) named macho := by
  have same : ∃ pe, em.is_pe = ok pe ∧ (projectEmulation em).is_pe = ok pe := by
    cases em <;> simp [projectEmulation, bald_args_types.bald_args_pe_gnu.Emulation.is_pe,
      bald_args_pe_gnu.Emulation.is_pe, core.cmp.PartialEq.ne.trait_default,
      core.cmp.PartialEq.ne.default, bald_args_pe_gnu.Emulation.Insts.CoreCmpPartialEqEmulation.eq,
      bald_args_types.bald_args_pe_gnu.Emulation.Insts.CoreCmpPartialEqEmulation.eq,
      Discriminant.read_discriminant, bald_args_types.bald_args_pe_gnu.Emulation.read_discriminant,
      bald_args_pe_gnu.Emulation.read_discriminant]
  obtain ⟨pe, left, right⟩ := same
  simp only [DriverProductionCommand.flags, ParserDriver.of, bald_args_pe_gnu.ParserDriver.of,
    left, right, bind_ok]
  cases driver <;> cases em <;>
    simp only [projectDriver, projectEmulation, bind_ok, parseFlags, project] <;> rfl

variable {σ δ ρ : Type} [bald_args_types.Foreign σ]
variable {disk : CoreLink.Files} {args : List String}

/-- Use the four arguments of the reached call, including the borrowed
environment value. Read flags from the return value of this very call. -/
def select (start : Result (Cut δ ρ)) : Result (Cut δ ρ × ParserDriver × Bool × Bool) := do
  let c ← start
  let parser ← ParserDriver.select c.program c.argv c.defaultPe c.emulation
  let flags ← parseFlags parser
  ok (c, parser, flags)

/-- No premise about encoding, word recognition, emulation or driver. -/
theorem canonical (h : Domain disk args) :
    List.Forall₂ DriverDriverEmulation.Word (line h).val args ∧
    inv.select args = .ok (⟨.bfd,false⟩, args) ∧
    bald_args_types.bald_args_pe_gnu.emulation .Gnu (some bfd) (line h) false none = ok .Other ∧
    ParserDriver.select (some bfd) (line h) false none = ok .Gnu ∧
    parseFlags ParserDriver.Gnu = ok (false,true) := by
  obtain ⟨profile,_,_,ordinary,chosen,_,em,driver,named,macho,_,_,_,_,_,_,_,route,_,_,flags,_⟩ :=
    joined (line := line h) h (raw h)
  refine ⟨raw h, profile, ordinary, chosen, ?_⟩
  rw [← ofFlags, ← route, chosen, bind_ok] at flags
  exact flags

theorem linkSelected (h : Domain disk args) (word : DriverNativeArgv.Word)
    (env : String → Option Str) (absent : env "LDEMULATION" = none)
    (diag : δ) (banner : Option String) (rejected : ρ) :
    select (DriverNativeArgv.link word env diag (args.map encode) bfd false banner rejected) =
      ok (⟨some bfd, line h, false, none, true, ["LDEMULATION"], ⟨false, [], 0⟩,
          diag, true, some false, some banner, some rejected⟩, .Gnu, false, true) := by
  obtain ⟨_,_,_,chosen,flags⟩ := canonical h
  unfold bfd at *
  rw [select, linkDirect unix_bfd h word env absent, bind_ok]
  simp only [chosen, bind_ok, flags]

theorem directSelected (h : Domain disk args) (word : DriverNativeArgv.Word)
    (env : String → Option Str) (absent : env "LDEMULATION" = none) (diag : δ) :
    select (options word env diag (args.map encode) (some bfd)) =
      ok (⟨some bfd, line h, false, none, true, ["LDEMULATION"], ⟨false, [], 0⟩,
          diag, false, none, none, none⟩, .Gnu, false, true) := by
  obtain ⟨_,_,_,chosen,flags⟩ := canonical h
  unfold bfd at *
  rw [select, direct unix_bfd h word env absent, bind_ok]
  simp only [chosen, bind_ok, flags]

#print axioms ofFlags
#print axioms canonical
#print axioms linkSelected
#print axioms directSelected
end LinkReference.Equivalence.DriverNativeSelector
