import DriverNativeSelectorControls
import DriverSelectedCall

/-! Follow the link caller with bare ld.bfd, the ordinary empty environment
and the finite PC yield sequence. The callback on native words is arbitrary.
The single Cut returned by link supplies every selector argument and all the
borrowed slots. The banner stays in the caller. -/
namespace LinkReference.Equivalence.DriverNativeInit
open Aeneas Aeneas.Std Result
open DriverGnuDomain (argv)
open DriverNativeArgv (Word Cut encode line linkDirect)
open DriverNativeSelector (pairDomain parseFlags project linkSelected)
open DriverDriverEmulation (bfd unix_bfd)
open DriverSelectedCall (selectedCall plain plain_fields projectParser)
open DriverCommandInit (Frame Reached parse_with_diagnostics_inner)
open bald_args_types.bald_args_pe_gnu (ParserDriver)

theorem transport (p : ParserDriver) : project p = projectParser p := by
  cases p <;> first | rfl | rename_i table; cases table <;> rfl

variable {σ D R : Type} [bald_args_types.Foreign σ]

/-- The words in the seventh operand come from the same slice that was
selected. The third operand represents all three native fields. The sixth
is the borrowed rejection slot, independent of the probe and banner. -/
theorem linkInputs (strip : Bool) (word : Word) (diag : D)
    (banner : Option String) (rejected : R) :
    let args := argv strip ["a.o","b.o"]
    let entry := DriverNativeArgv.link word (fun _ => none) diag (args.map encode)
      bfd false banner rejected
    ∃ (c : Cut D R) (parser : ParserDriver) (r : Reached D R),
      entry = ok c ∧
      c = ⟨some bfd, line (pairDomain strip), false, none, true, ["LDEMULATION"],
        ⟨false, [], 0⟩, diag, true, some false, some banner, some rejected⟩ ∧
      DriverNativeSelector.select entry = ok (c, parser, r.lld, r.driver matches .Gnu) ∧
      ParserDriver.select c.program c.argv c.defaultPe c.emulation = ok parser ∧
      parser = .Gnu ∧ parseFlags parser = ok (false,true) ∧
      DriverProductionCommand.flags .Gnu .Other c.named false =
        ok (r.lld, r.driver matches .Gnu) ∧
      parse_with_diagnostics_inner
        (Frame.mk c.diagnostics (some "ld.bfd") none .inputs c.rejected c.defaultPe
          args plain (project parser) none) = some r ∧
      r.call.errors = (c.diagnostics, []) ∧
      r.call.options = (none, DriverCommandInit.Slash.defaults, project parser) ∧
      r.call.native = plain ∧ r.call.native.active = c.native.active ∧
      r.call.native.tokens.val.map (fun t => (t.1.val,t.2.val)) = c.native.tokens ∧
      r.call.native.consumed.val = c.native.consumed ∧
      r.call.scriptRemap = none ∧ r.call.incremental = none ∧
      r.call.rejected = c.rejected ∧ r.call.input = (args, .options, some "ld.bfd") ∧
      List.Forall₂ CommandWords.Text c.argv.val r.call.input.1 ∧
      c.argv.val = r.call.input.1.map CommandWords.str ∧
      (∃ os p spelling, c.program = some os ∧
        bald_args_types.std.ffi.os_str.OsStr.to_str os = ok (some p) ∧
        CommandWords.Text p spelling ∧ r.call.input.2.2 = some spelling) ∧
      r.pe = false ∧ r.elfSyntax = false ∧ r.driver = .Gnu ∧ r.lld = false ∧
      r.elfLld = false ∧ r.fatal = none ∧ r.silent = false ∧
      r.call.options.2.2.script_search = ok .ParsedDirectories ∧
      r.call.options.2.2.grammar = ok .Gnu ∧ r.call.options.2.2.lld_semantics = ok false := by
  let h := pairDomain strip
  have start := linkDirect unix_bfd h word (fun _ => none) rfl diag banner rejected
  have picked := linkSelected h word (fun _ => none) rfl diag banner rejected
  obtain ⟨words,_,_,_,bits⟩ := DriverNativeSelector.canonical h
  obtain ⟨p,d,e,b,m,r,run,chosen,_,tuple,flags,hit,errors,options,native,active,remap,inc,
    slot,input,texts,⟨s,spelling,decoded,bytes,program⟩,pe,elf,driver,lld,rest⟩ :=
    selectedCall strip diag (some rejected) plain plain_fields.1 h words
  rw [← transport] at hit options
  subst p
  cases tuple
  refine ⟨_,.Gnu,r,start,rfl,?_,run,rfl,bits,flags,hit,errors,options,native,active,?_,?_,
    remap,inc,slot,input,texts,?_,⟨bfd,s,spelling,rfl,decoded,bytes,program⟩,pe,elf,
    driver,lld,rest⟩
  · rw [lld,driver]
    exact picked
  · rw [native]
    exact plain_fields.2.1
  · rw [native]
    exact plain_fields.2.2
  · rw [input]
    exact Slice.from_val _ _

#print axioms transport
#print axioms linkInputs
end LinkReference.Equivalence.DriverNativeInit
