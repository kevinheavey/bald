import DriverSelectedCallProjection
import DriverCommandInit
import CommandWords

/-! From the prepared slice at ParserDriver::select to the seven arguments
of parse_options. At this cut we have a diagnostics reference, a rejection
slot, the actual returned native Parse and its words. Specialize the
caller to bare ld.bfd, no LDEMULATION, default_pe false, Target::Inputs
and no incremental request. No parser choice is part of the input. -/
namespace LinkReference.Equivalence.DriverSelectedCall
open Aeneas Aeneas.Std Result
open DriverDriverEmulation (Word bfd unix_bfd)
open DriverGnuDomain (Domain argv)
open DriverCommandInit (Frame Reached parse_with_diagnostics_inner)
open bald_args_types.bald_args_pe_gnu (ParserDriver)
open DriverProductionCommand (flags)

theorem text {line : List Str} {args : List String} :
    List.Forall₂ Word line args ↔ List.Forall₂ CommandWords.Text line args := Iff.rfl

/-- Match the Unix bytes seen by selection with the text used in the
MIR program operand, which also reaches the slash-option check. -/
theorem program :
    bald_args_types.std.ffi.os_str.OsStr.to_str bfd = ok (some DriverDriverSelect.bfd) ∧
    CommandWords.Text DriverDriverSelect.bfd "ld.bfd" := by
  refine ⟨unix_bfd.text, CommandWords.text_of_bytes ?_⟩
  with_unfolding_all rfl

/-- Realize the ordinary preamble observation (false, [], 0) in the
translated native type. This proves representation only. -/
def plain : bald_native_argv.Parse :=
  ⟨false, alloc.vec.Vec.from [] (by simp), 0#usize⟩

theorem plain_fields :
    plain.active = false ∧
    plain.tokens.val.map (fun t => (t.1.val, t.2.val)) = ([] : List (Nat × Nat)) ∧
    plain.consumed.val = 0 := by
  exact ⟨rfl,rfl,rfl⟩

variable {σ : Type} [bald_args_types.Foreign σ]
variable {D R : Type} {disk : CoreLink.Files} {line : Slice Str}

/-- Native preparation ends at the parameters of this theorem. For an
inactive Parse we keep even its tokens and consumed count by identity.
The selected enum crosses the extraction boundary via projectParser.
The flags are those of the reached of call on the very same slice. -/
theorem selectedCall (strip : Bool) (diag : D) (rejected : Option R)
    (native : bald_native_argv.Parse) (inactive : native.active = false)
    (domain : Domain disk (argv strip ["a.o", "b.o"]))
    (prepared : List.Forall₂ Word line.val (argv strip ["a.o", "b.o"])) :
    ∃ chosen driver em named macho, ∃ (r : Reached D R),
      ParserDriver.select (some bfd) line false none = ok chosen ∧
      chosen = .Gnu ∧
      bald_args_pe_gnu.ParserDriver.of driver em named macho = ok (projectParser chosen) ∧
      (driver, em, named, macho) = (.Gnu, .Other, true, false) ∧
      flags driver em named macho = ok (r.lld, r.driver matches .Gnu) ∧
      parse_with_diagnostics_inner
        (Frame.mk diag (some "ld.bfd") none .inputs rejected false
          (argv strip ["a.o", "b.o"]) native (projectParser chosen) none) = some r ∧
      r.call.errors = (diag, []) ∧
      r.call.options = (none, DriverCommandInit.Slash.defaults, projectParser chosen) ∧
      r.call.native = native ∧ r.call.native.active = false ∧
      r.call.scriptRemap = none ∧ r.call.incremental = none ∧ r.call.rejected = rejected ∧
      r.call.input = (argv strip ["a.o", "b.o"], .options, some "ld.bfd") ∧
      List.Forall₂ CommandWords.Text line.val r.call.input.1 ∧
      (∃ p spelling, bald_args_types.std.ffi.os_str.OsStr.to_str bfd = ok (some p) ∧
        CommandWords.Text p spelling ∧ r.call.input.2.2 = some spelling) ∧
      r.pe = false ∧ r.elfSyntax = false ∧ r.driver = .Gnu ∧ r.lld = false ∧
      r.elfLld = false ∧ r.fatal = none ∧ r.silent = false ∧
      r.call.options.2.2.script_search = ok .ParsedDirectories ∧
      r.call.options.2.2.grammar = ok .Gnu ∧ r.call.options.2.2.lld_semantics = ok false := by
  obtain ⟨chosen,driver,em,named,macho,_,run,gnu,proj,ofRun,tuple,bits⟩ :=
    selection domain prepared
  obtain ⟨r,hit,input,inc,_,remap,kept,quiet,search,grammar,lld⟩ :=
    DriverCommandInit.start_inputs diag native rejected strip inactive
  have exactCall := Option.some.inj (hit.symm.trans
    (DriverCommandInit.operands diag native rejected none .inputs strip))
  refine ⟨chosen,driver,em,named,macho,r,run,gnu,ofRun,tuple,?_,?_,?_,?_,kept,quiet,remap,inc,
    ?_,input,?_,⟨_,_,program.1,program.2,?_⟩,?_,?_,?_,?_,?_,?_,?_,search,grammar,lld⟩
  · rw [exactCall]
    exact bits
  · rw [proj]
    exact hit
  · rw [exactCall]
  · rw [proj,exactCall]
  · rw [exactCall]
  · rw [input]
    exact text.mp prepared
  · rw [input]
  all_goals rw [exactCall]

#print axioms text
#print axioms program
#print axioms plain_fields
#print axioms selectedCall
end LinkReference.Equivalence.DriverSelectedCall
