import CliArityTables
import CliText

/-! Order of the dialect-specific fallbacks after common options. -/
open Aeneas Aeneas.Std Result CliText
namespace CliWidths

attribute [local implicit_reducible] Str
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

variable {σ : Type} [Tables σ]

def unix : Driver → Bool
  | .Ld | .Gnu | .GnuPe => true
  | _ => false

def exactWidth (d : Driver) (w : Str) : Std.Usize :=
  match Tables.exact d w with
  | some (n, _) => n
  | none => 0#usize

def standard (d : Driver) (w : Str) : Std.Usize :=
  match d with
  | .Native => nativeWidth w
  | .Ld | .Gnu | .GnuPe =>
    if 2 < (bytes w).length then gnuWidth d w else (CliGnu.arity w).getD (exactWidth d w)
  | _ => exactWidth d w

def fallback (d : Driver) (w : Str) (next : Option Str) : Std.Usize :=
  if unix d && (w == toStr "--shuffle-sections" || w == toStr "-shuffle-sections") then
    match d with
    | .Ld => 1#usize
    | _ => 0#usize
  else
    let result := standard d w
    match d with
    | .Native | .GnuPe =>
      if 2 < (bytes w).length then (Tables.pe d w next).getD result else result
    | _ => result

theorem order (d : Driver) (w : Str) (next : Option Str) :
    scan.remaining d w next = ok (fallback d w next) := by
  by_cases long : 2 < (Slice.val w).length <;> cases d <;> simp [scan.remaining, unix, fallback, standard, core.str.Str.len, Slice.len,
      bytes, UScalar.lt_equiv, long, Driver.Insts.CoreCmpPartialEqDriver.eq, Discriminant.read_discriminant,
      Driver.read_discriminant, scan.pe_operands, native, gnu, bald_args_spelling.scan.gnu_operands, CliGnu.operands,
      exactEntry, Aeneas.Std.lift, unwrap]
  all_goals
    simp only [exactWidth, Option.getD, core.convert.num.FromUsizeBool.from, Bool.false_eq_true, ↓reduceIte]
    repeat' first | rfl | split <;> simp_all

end CliWidths
