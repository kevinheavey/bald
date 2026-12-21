import CliValidateRefines
import CliPrepare

/-! Connect the actual grammar, validation, PE library decision and
preparation calls. Other early exits in the parser (for example ld64
warnings) must let the word reach these steps. Rejection is represented
at the validation boundary, before driver-specific diagnostic handling. -/
open Aeneas Aeneas.Std Result core.iter.traits.iterator
open bald_args_pe_gnu (ParserDriver)
open bald_args_spelling (ArgumentCursor)
open CliDriver.Parser CliText CliNumeric

namespace CliWidths.Check

def translate : bald_args_pe_gnu.bald_driver_options.Driver → Driver
  | .Native => .Native
  | .Ld => .Ld
  | .Gnu => .Gnu
  | .GnuPe => .GnuPe
  | .Elf => .Elf
  | .Macho => .Macho
  | .Coff => .Coff
  | .Mingw => .Mingw

def dialect : CliDriver.Grammar → Driver
  | .native => .Native
  | .ld => .Ld
  | .bfd => .Gnu
  | .gnuPe => .GnuPe
  | .elf => .Elf
  | .macho => .Macho
  | .coff => .Coff
  | .mingw => .Mingw

theorem selected (p : ParserDriver) :
    (do let d ← p.grammar; ok (translate d)) = ok (dialect (model p).1) := by
  have eq : p.grammar = ok (driver (model p).1) := by
    exact (decisions p).1
  rw [eq, bind_ok]
  cases (model p).1 <;> rfl

inductive Outcome (I : Type)
  | outside
  | lib (value : Str)
  | prepared (head : Str) (replacement : Option (Str × Str)) (rest : ArgumentCursor I)

variable {σ : Type} [Tables σ] {I : Type}

def run (it : Iterator I Str) (p : ParserDriver) (i : I) (lld : Bool) (w src : Str)
    (retry : Bool) : Result (Outcome I) := do
  let d ← (do let raw ← p.grammar; ok (translate raw))
  let check ← validate d w
  match check with
  | none => ok .outside
  | some m =>
    let lib ← m.pe_library d w
    match lib with
    | some v => ok (.lib v)
    | none =>
      let ((head,parts),rest) ← p.prepare_argument it ⟨i,none,lld⟩ w src retry m.short_joined
      ok (.prepared head parts rest)

def result (p : ParserDriver) (i : I) (lld : Bool) (w src : Str)
    (retry : Bool) (v : Option Str) (j : I) : Outcome I :=
  let g := (model p).1
  let d := dialect g
  match verdict d w with
  | none => .outside
  | some m =>
    match library d m.short_joined w with
    | some lib => .lib lib
    | none =>
      let (head,rest) := CliNormalize.expected i lld g w src retry m.short_joined v j
      .prepared head (CliNormalize.replacement g head m.short_joined) rest

theorem prepare (it : Iterator I Str) (p : ParserDriver) (i : I) (lld : Bool) (w src : Str)
    (retry : Bool) {v : Option Str} {j : I} (h : AsciiEdges w) (read : it.next i = ok (v,j)) :
    run it p i lld w src retry = ok (result p i lld w src retry v j) := by
  rw [run, selected, bind_ok, classify _ _ h, bind_ok, result]
  cases verdict (dialect (model p).1) w with
  | none => rfl
  | some m =>
    simp only [selectLibrary, bind_ok]
    cases library (dialect (model p).1) m.short_joined w with
    | some => rfl
    | none =>
      have call := CliNormalize.decision it p i lld w src retry m.short_joined read
      cases e : CliNormalize.expected i lld (model p).1 w src retry m.short_joined v j with
      | mk a b => simp [e, uncurry] at call ⊢; simp [call, uncurry]

end CliWidths.Check
