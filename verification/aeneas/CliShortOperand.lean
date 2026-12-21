import CliParserRefines
import CliJoined
import CliGnuKnown

/-! The parser must preserve a valued GNU short letter followed by a
PE-only long name. GNU long names and the shared base-file extension
are exceptions. The word before the first equals is the lookup key. -/
open Aeneas Aeneas.Std Result CliSpelling CliText
open bald_args_pe_gnu
namespace CliNormalize

attribute [local implicit_reducible] Str
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

theorem contains (s : Slice Std.U8) (b : Std.U8) :
    core.slice.Slice.contains core.cmp.PartialEqU8 s b = ok (decide (b ∈ s.val)) := by
  unfold core.slice.Slice.contains
  induction s.val with
  | nil => rfl
  | cons c cs ih =>
    by_cases h : b = c <;> simp [List.anyM, h, ih]
    rfl

def letters := bytes (toStr "aAbcefFGhIlLmOoPRTuYyz")

theorem takesValue (b : Std.U8) :
    bald_args_pe_gnu.bald_args_spelling.scan.gnu_short_takes_value b = ok (decide (b ∈ letters)) := by
  simp only [bald_args_pe_gnu.bald_args_spelling.scan.gnu_short_takes_value, Aeneas.Std.lift, bind_ok, contains]
  apply congrArg (fun xs : List Std.U8 => ok (decide (b ∈ xs)))
  decide +kernel

variable {σ : Type} [CliWidths.Tables σ]

def key (body : Str) : Str :=
  match parts body with
  | some (k,_) => k
  | none => body

def keep (arg body : Str) : Bool :=
  decide (key body ≠ toStr "base-file") &&
  (CliWidths.Tables.peExact (key body)).isSome && !CliGnu.known arg

def protect (arg : Str) : Bool :=
  match undash arg with
  | none => false
  | some body =>
    match bytes body with
    | b :: _ :: _ => decide (b ∈ letters) && keep arg body
    | _ => false

theorem guarded (arg : Str) : elf_short_operand arg = ok (protect arg) := by
  simp only [elf_short_operand, strip, bind_ok, protect]
  cases undash arg with
  | none => rfl
  | some body =>
    match eq : Slice.val body with
    | [] => simp [core.str.Str.as_bytes, bytes, eq]
    | [b] => simp [core.str.Str.as_bytes, bytes, eq, UScalar.le_equiv]
    | b :: c :: tail =>
      cases sep : parts body
      case' some pair => cases pair
      all_goals simp [core.str.Str.as_bytes, bytes, eq, UScalar.le_equiv, Slice.index_usize, takesValue,
        parts_eq, sep, keep, key, core.option.Option.unwrap_or, Aeneas.Std.lift,
        core.cmp.impls.PartialEqShared.ne, core.option.Option.is_some,
        bald_args_pe_gnu.bald_driver_options.scan.pe_arity,
        bald_args_pe_gnu.bald_args_spelling.known_gnu_long_option,
        CliWidths.bald_args_spelling.known_gnu_long_option, CliGnu.recognize]
      all_goals split_ifs <;> simp_all

end CliNormalize
