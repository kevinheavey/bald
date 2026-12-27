import DriverNativeInit
import DriverParseFront

/-! Stop at the parser entry. The two ParserDriver types come from
args-pe-gnu and args-parser. Move the selected constructor explicitly. -/
namespace LinkReference.Equivalence.DriverNativeInit
open Aeneas Aeneas.Std Result
open DriverGnuDomain (argv)
open DriverNativeArgv (Word Cut encode)
open DriverNativeSelector (project)
open DriverDriverEmulation (bfd)
open DriverCommandInit (Frame Reached parse_with_diagnostics_inner)
open bald_args_types.bald_args_pe_gnu (ParserDriver)

def frontParser : bald_args_pe_gnu.ParserDriver →
    bald_args_parser.bald_args_pe_gnu.ParserDriver
  | .Native => .Native
  | .Gnu => .Gnu
  | .Ld => .Ld
  | .GnuPe .Unspecified => .GnuPe .Unspecified
  | .GnuPe .I386 => .GnuPe .I386
  | .GnuPe .Amd64 => .GnuPe .Amd64
  | .Elf b => .Elf b
  | .Macho x y => .Macho x y
  | .Coff b => .Coff b
  | .Mingw => .Mingw

/-- The supplied equality is exactly DriverParseFrontRead.words. -/
theorem sameSlice {strip : Bool} {a b : Slice Str}
    (ha : a.val = (argv strip ["a.o","b.o"]).map CommandWords.str)
    (hb : b.val = (argv strip ["a.o","b.o"]).map CommandWords.str) : a = b :=
  by apply Slice.ext; exact ha.trans hb.symm

variable {σ D R : Type} [bald_args_types.Foreign σ]

/-- The input to the front proof is the slice of the returned cut.
Use _2.2 of the reached call for the translated parser queries. -/
theorem frontInputs (strip : Bool) (word : Word) (diag : D)
    (banner : Option String) (rejected : R) :
    let args := argv strip ["a.o","b.o"]
    let entry := DriverNativeArgv.link word (fun _ => none) diag (args.map encode)
      bfd false banner rejected
    ∃ (c : Cut D R) (p : ParserDriver) (r : Reached D R),
      entry = ok c ∧ DriverNativeSelector.select entry = ok (c,p,false,true) ∧
      parse_with_diagnostics_inner
        (Frame.mk c.diagnostics (some "ld.bfd") none .inputs c.rejected c.defaultPe
          args DriverSelectedCall.plain (project p) none) = some r ∧
      r.call.options.2.2 = project p ∧ r.call.input.1 = args ∧
      List.Forall₂ CommandWords.Text c.argv.val r.call.input.1 ∧
      c.argv.val = args.map CommandWords.str ∧ c.argv.val = DriverParseFront.argv strip ∧
      (∀ b : Slice Str, b.val = args.map CommandWords.str → c.argv = b) ∧
      bald_args_parser.bald_args_pe_gnu.ParserDriver.of .Gnu .Other c.named false =
        ok (frontParser r.call.options.2.2) ∧
      frontParser r.call.options.2.2 = .Gnu ∧
      DriverParseFront.flags (frontParser r.call.options.2.2) =
        ok (false,r.lld,r.driver matches .Gnu) := by
  obtain ⟨c,p,r,start,cut,picked,_,chosen,_,_,hit,_,options,_,_,_,_,_,_,_,input,texts,words,
    _,_,_,driver,lld,_⟩ := linkInputs strip word diag banner rejected
  have selected : r.call.options.2.2 = project p := by rw [options]
  rw [lld,driver] at picked
  rw [input] at words
  refine ⟨c,p,r,start,picked,hit,selected,by rw [input],texts,words,?_,
    fun _ eq => sameSlice words eq,?_,?_,?_⟩
  · rw [words]
    cases strip <;> simp only [DriverParseFront.argv, argv, CommandWords.toStr_str,
      Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil]
  · rw [selected,chosen]
    exact (DriverParseFront.grammar .Other c.named false).1
  · rw [selected,chosen]
    rfl
  · rw [selected,chosen,lld,driver]
    exact DriverParseFront.gnuFlags

#print axioms sameSlice
#print axioms frontInputs
end LinkReference.Equivalence.DriverNativeInit
