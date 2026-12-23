import CliDiagnostics

/-! Select the last-occurrence grammar with the Rust parser's own
driver decision and closure. Slash words go to another handler. The
COFF driver here keeps only double-dash options. -/
open Aeneas Aeneas.Std Result CliText core.str.pattern
open bald_args_parser bald_args_parser.bald_args_last_wins
open bald_args_parser.bald_args_pe_gnu bald_args_parser.bald_driver_options
open CliDeferred.Extracted

namespace CliSlot

def policy : ParserDriver → Option Grammar
  | .Native | .Ld | .Elf false => some .ElfLld
  | .Mingw => some .MingwLld
  | .Coff _ => some .Coff
  | .Gnu | .GnuPe _ | .Macho _ _ | .Elf true => none

def eligible (driver : ParserDriver) (arg : Str) : Option Grammar :=
  if (bytes arg).head? = some 47#u8 then none
  else match policy driver with
  | some .Coff => if [45#u8,45#u8].isPrefixOf (bytes arg) then some .Coff else none
  | other => other

theorem defaultGrammar (driver : ParserDriver) :
    last_wins_grammar driver = ok (policy driver) := by
  cases driver <;> try rename_i b; cases b
  all_goals
    simp [last_wins_grammar, ParserDriver.grammar, ParserDriver.is_pe, ParserDriver.lld_semantics,
      Driver.Insts.CoreCmpPartialEqDriver.eq, Discriminant.read_discriminant, Driver.read_discriminant, policy]

def choose (driver : ParserDriver) (arg : Str) : Result (Option Grammar) := do
  let f ← last_wins_grammar driver
  last_wins_grammar.closure.Insts.CoreOpsFunctionFnTupleShared0StrOptionGrammar.call f arg

theorem selected (driver : ParserDriver) (arg : Str) : choose driver arg = ok (eligible driver arg) := by
  have slash : character '/' = [47#u8] := by decide +kernel
  have two : bytes (toStr "--") = [45#u8,45#u8] := by decide +kernel
  have first (bs : Key) : [47#u8].isPrefixOf bs = true ↔ bs.head? = some 47#u8 := by
    cases bs with
    | nil => simp
    | cons a bs =>
      by_cases h : a = 47#u8
      · subst a; simp
      · simp [h, Ne.symm h]
  simp only [choose, defaultGrammar, bind_ok, eligible]
  cases policy driver with
  | none =>
    simp only [last_wins_grammar.closure.Insts.CoreOpsFunctionFnTupleShared0StrOptionGrammar.call,
      startsChar, slash, bind_ok, first]
    split <;> rfl
  | some g =>
    cases g <;>
      simp only [last_wins_grammar.closure.Insts.CoreOpsFunctionFnTupleShared0StrOptionGrammar.call,
        startsChar, slash, bind_ok, first, starts, two] <;> split_ifs <;> rfl

theorem destinationOf (driver : ParserDriver) (arg : Str) :
    (do
      let g ← choose driver arg
      bald_args_last_wins.Occurrence.slot ⟨arg, g⟩) =
    ok ((eligible driver arg).bind (lookup arg)) := by
  rw [selected, bind_ok, slot_eq]
  rfl


/-- Run the actual per-word selection on a sequence of handled words
and their validation results. A word is supplied once, after spelling
normalization. A slash handler uses Deferred.coff separately. -/
def assign {E : Type} (driver : ParserDriver) : List (Str × Option E) → Result (List (Event E))
  | [] => ok []
  | (arg, e) :: os => do
    let g ← choose driver arg
    let rest ← assign driver os
    ok ((⟨arg, g⟩, e) :: rest)

def events {E : Type} (driver : ParserDriver) (os : List (Str × Option E)) : List (Event E) :=
  os.map fun (arg, e) => (⟨arg, eligible driver arg⟩, e)

theorem assigned {E : Type} (driver : ParserDriver) (os : List (Str × Option E)) :
    assign driver os = ok (events driver os) := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    rcases o with ⟨arg, e⟩
    simp [assign, selected, ih, events]

variable {σ : Type} [Payload σ]

theorem fromWords (driver : ParserDriver) (os : List (Str × Option anyhow.Error))
    (room : os.length ≤ Std.Usize.max) :
    ∃ r, (do
      let tagged ← assign driver os
      check tagged) = ok (expected (events driver os), r) := by
  rw [assigned, bind_ok]
  exact diagnostics _ (by simpa [events] using room)

end CliSlot
