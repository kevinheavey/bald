import CliGuardRefines
import CliValidateRun

/-! From the selected driver and a switch after COFF normalization to
a classified early exit, GNU spelling conflict, PE library or prepared
argument. Only the last branch can advance the argument cursor. -/
open Aeneas Aeneas.Std Result core.iter.traits.iterator
open bald_args_pe_gnu (ParserDriver)
open CliDriver.Parser CliWidths.Check CliNumeric

namespace CliGuard
open CliGuard.bald_driver_options switch
set_option maxHeartbeats 1500000

def convert : CliWidths.Driver → Driver
  | .Native => .Native
  | .Ld => .Ld
  | .Gnu => .Gnu
  | .GnuPe => .GnuPe
  | .Elf => .Elf
  | .Macho => .Macho
  | .Coff => .Coff
  | .Mingw => .Mingw

@[simp] theorem grammar_convert (d : CliWidths.Driver) : grammar (convert d) = d := by
  cases d <;> rfl

variable {σ : Type} [CliWidths.Tables σ]

def choice (d : CliWidths.Driver) (w : Str) (gold elfLld : Bool) : Action :=
  (priority w gold).getD (afterCheck (convert d) w elfLld (verdict d w))

theorem gate (d : CliWidths.Driver) (w : Str) (gold elfLld : Bool) (edges : AsciiEdges w) :
    inspect (convert d) w gold elfLld = ok (choice d w gold elfLld) := by
  have valid : validate (convert d) w = ok (verdict d w) := by
    rw [validate, grammar_convert, classify _ _ edges]
  rw [early, choice]
  cases priority w gold with
  | some => rfl
  | none => exact validated_eq _ _ _ valid

theorem accepted {d : CliWidths.Driver} {w : Str} {gold elfLld : Bool} {m : Matched} {skip test : Bool}
    (h : choice d w gold elfLld = .Accepted m skip test) :
    verdict d w = some m ∧ skip = ignored w ∧ test = probe (convert d) elfLld := by
  have noAccept : ∀ a, priority w gold = some a → a ≠ .Accepted m skip test := by
    intro a ha
    unfold priority at ha
    split_ifs at ha <;> simp at ha <;> subst a <;> simp
  unfold choice at h
  cases e : priority w gold with
  | some a => exact False.elim (noAccept a e (by simpa [e] using h))
  | none =>
    rw [e, Option.getD_none] at h
    cases v : verdict d w with
    | none => simp [v, afterCheck] at h
    | some n =>
      rw [v] at h
      cases d <;> simp [convert, afterCheck] at h ⊢ <;> grind

variable {I : Type}

def proceed (it : Iterator I Str) (p : ParserDriver) (i : I) (elfLld : Bool)
    (w src : Str) (retry : Bool) (d : CliWidths.Driver) (m : Matched) : Result (Outcome I) := do
  let lib ← m.pe_library d w
  match lib with
  | some v => ok (.lib v)
  | none =>
    let ((head,parts),rest) ← p.prepare_argument it ⟨i,none,elfLld⟩ w src retry m.short_joined
    ok (.prepared head parts rest)

def evaluate (it : Iterator I Str) (p : ParserDriver) (i : I) (w src : Str) (gold retry : Bool) :
    Result (Action × Option (Char ⊕ Outcome I)) := do
  let d ← (do let raw ← p.grammar; ok (translate raw))
  let elfLld ← p.elf_lld_syntax
  let a ← inspect (convert d) w gold elfLld
  match a with
  | .Accepted m _ test =>
    let conflict ← if test then CliConflict.misread_long_option w else ok none
    match conflict with
    | some c => ok (a, some (.inl c))
    | none => do
      let out ← proceed it p i elfLld w src retry d m
      ok (a, some (.inr out))
  | _ => ok (a, none)

def forecast (p : ParserDriver) (i : I) (w src : Str) (gold retry : Bool) (v : Option Str) (j : I) :
    Action × Option (Char ⊕ Outcome I) :=
  let g := (model p).1
  let a := choice (dialect g) w gold (CliDriver.elfSyntax g)
  (a, match a with
    | .Accepted _ _ test =>
      match (if test then collision w else none) with
      | some c => some (.inl c)
      | none => some (.inr (result p i (CliDriver.elfSyntax g) w src retry v j))
    | _ => none)

theorem route (it : Iterator I Str) (p : ParserDriver) (i : I) (w src : Str) (gold retry : Bool)
    {v : Option Str} {j : I} (edges : AsciiEdges w) (read : it.next i = ok (v,j)) :
    evaluate it p i w src gold retry = ok (forecast p i w src gold retry v j) := by
  have syntaxMode : p.elf_lld_syntax = ok (CliDriver.elfSyntax (model p).1) := (decisions p).2.2.1
  rw [evaluate, selected, bind_ok, syntaxMode, bind_ok, gate _ _ _ _ edges, bind_ok, forecast]
  cases h : choice (dialect (model p).1) w gold (CliDriver.elfSyntax (model p).1)
  case Accepted m skip test =>
    have passed := (accepted h).1
    have finish : proceed it p i (CliDriver.elfSyntax (model p).1) w src retry (dialect (model p).1) m =
        ok (result p i (CliDriver.elfSyntax (model p).1) w src retry v j) := by
      simpa only [CliWidths.Check.run, selected, bind_ok, classify _ _ edges, passed, proceed]
        using! prepare it p i (CliDriver.elfSyntax (model p).1) w src retry edges read
    cases test <;> cases e : collision w <;> simp [misread, e, finish]
  all_goals rfl

end CliGuard
