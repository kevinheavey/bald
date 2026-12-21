import CliValidateNames
import CliValidateFlags
import CliGnuRefines

/-! GNU validation excludes foreign spellings. An ELF declaration, a
MinGW declaration in GNU PE mode, a permitted short spelling, a cluster,
a known GNU name or a resolved abbreviation can keep an otherwise
foreign option in the parser. -/
open Aeneas Aeneas.Std Result CliText
namespace CliWidths.Check

attribute [local implicit_reducible] Str
set_option maxHeartbeats 3000000
set_option maxRecDepth 7000

def letters (single : Bool) :=
  if single then bytes (toStr "aAbdcDeEfFgGhHiIlLmMnNoOpPqQrRsStTuUvVxXyYz")
  else bytes (toStr "aAbefFGhIlLmNoOpPRuUyYz")

def switches := bytes (toStr "dEgiMnNqrsStvVwxX()")

private abbrev letter := accepts_gnu.closure.Insts.CoreOpsFunctionFnOnceTupleU8Bool
private abbrev each := accepts_gnu.closure_1.Insts.CoreOpsFunctionFnMutTupleU8Bool

theorem initial (o : Option Std.U8) (single : Bool) :
    core.option.Option.is_some_and letter o single =
      ok (o.any (fun b => decide (b ∈ letters single))) := by
  cases o with
  | none => rfl
  | some b =>
    cases single <;> simp only [core.option.Option.is_some_and, Option.any, letters,
      accepts_gnu.closure.Insts.CoreOpsFunctionFnOnceTupleU8Bool.call_once, ↓reduceIte,
      Aeneas.Std.lift, bind_ok, CliNormalize.contains]
    all_goals
      apply congrArg (fun xs : List Std.U8 => ok (decide (b ∈ xs)))
      decide +kernel

def switch (b : Std.U8) := decide (b ∈ switches)

private theorem char (b : Std.U8) : each.call_mut () b = ok (switch b, ()) := by
  simp only [accepts_gnu.closure_1.Insts.CoreOpsFunctionFnMutTupleU8Bool.call_mut,
    Aeneas.Std.lift, bind_ok, CliNormalize.contains]
  apply congrArg (fun xs : List Std.U8 => ok (decide (b ∈ xs), ()))
  decide +kernel

theorem allSwitches (xs : List Std.U8) :
    core.str.iter.IteratorBytes.all each ⟨xs⟩ () = ok (xs.all switch, ⟨core.str.iter.Bytes.afterAll switch xs⟩) :=
  core.str.iter.IteratorBytes.all_eq each ⟨xs⟩ () switch char

variable {σ : Type} [Tables σ]

def allowed (d : Driver) (w : Str) (xs : List Std.U8) :=
  let short := !begins w (toStr "--") && xs.head?.any (fun b => decide (b ∈ letters (decide (xs.length = 1))))
  let cluster := decide (xs.length > 1) && xs.all switch
  let foreign := hit w 1 || hit w 2 || Tables.coff.accepts true w
  short || hit w 0 || (decide (d = .GnuPe) && hit w 2) || !foreign || cluster ||
    CliGnu.known w || (CliAbbrev.expand w).isSome

def gnu (d : Driver) (w : Str) : Bool :=
  (CliSpelling.undash w).any (fun rest => allowed d w (bytes rest))

theorem checkGnu (d : Driver) (w : Str) :
    accepts_gnu d w = ok (gnu d w) := by
  rw [accepts_gnu, CliSpelling.strip, bind_ok, gnu]
  cases CliSpelling.undash w with
  | none => rfl
  | some r =>
    obtain ⟨a,b,read,elf,pe,other⟩ := vocabularies w
    have coffHit : (do let m ← matched .Coff w; ok m.isSome) =
        ok (Tables.coff.accepts true w) := by
      rw [matchSchema .Coff w rfl, bind_ok]
      simp only [Tables.map, folded]
      by_cases yes : Tables.coff.accepts true w = true <;> simp [yes]
    have len : (Slice.len r > 1#usize) = ((Slice.val r).length > 1) := by simp
    have unit : (Slice.len r = 1#usize) = ((Slice.val r).length = 1) := by simp [UScalar.eq_equiv]
    simp only [core.str.Str.as_bytes, core.slice.Slice.first, core.option.Option.copied,
      core.str.Str.len, starts, initial, bind_ok, GNU, read, Aeneas.Std.lift, uncurry,
      elf, pe, other, coffHit, core.option.Option.is_some, eqDriver,
      core.str.Str.bytes, allSwitches, bald_args_spelling.known_gnu_long_option, CliGnu.recognize,
      bald_args_spelling.scan.gnu_expansion, CliGnu.scan.gnu_expansion, CliAbbrev.expansion, Option.any,
      ← CliChoice.Extracted.distribute, allowed, begins, bytes, len, unit]
    clear read elf pe other coffHit len unit
    grind

end CliWidths.Check
