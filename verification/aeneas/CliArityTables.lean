import CliNativeExact
import CliGnuRefines

/-! Resolve competing declarations. The packed GNU table combines ELF
(bit 0), Mach-O (bit 1) and MinGW (bit 2). A Mach-O-only name cannot
supply an arity to GNU. Native mode consults its own exact lookup first. -/

open Aeneas Aeneas.Std Result

namespace CliWidths
attribute [local implicit_reducible] Str
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {σ : Type} [Tables σ]

def nativeWidth (w : Str) : Std.Usize :=
  if w = toStr "-thread_count" then 1#usize else
  match Tables.native true w with
  | some (n, _) => n
  | none => if Tables.extension .Native w then 1#usize else (CliGnu.arity w).getD 0#usize

theorem native (w : Str) : scan.native_count w = ok (nativeWidth w) := by
  by_cases named : w = toStr "-thread_count"
  · simp [scan.native_count, nativeWidth, named]
  · simp [scan.native_count, nativeWidth, named, nativeEntry, scan.native_operand,
      bald_args_spelling.scan.gnu_operands, CliGnu.operands]
    cases Tables.native true w with
    | some pair => cases pair; rfl
    | none => cases Tables.extension .Native w <;> cases CliGnu.arity w <;> rfl

def mingw : Driver → Bool
  | .GnuPe => true
  | _ => false

theorem pe (d : Driver) :
    Driver.Insts.CoreCmpPartialEqDriver.eq d .GnuPe = ok (mingw d) := by
  cases d <;> simp [Driver.Insts.CoreCmpPartialEqDriver.eq, Discriminant.read_discriminant,
    Driver.read_discriminant, mingw]

def declaration (w : Str) : Option (Std.Usize × Std.U8) :=
  (Tables.native false w).filter (fun (_, mask) => mask &&& 5#u8 != 0#u8)

def gnuWidth (d : Driver) (w : Str) : Std.Usize :=
  match declaration w with
  | none => if Tables.extension d w then 1#usize else (CliGnu.arity w).getD 0#usize
  | some (n, mask) =>
    if (mingw d && mask &&& 4#u8 != 0#u8) ||
        (n != 0#usize && !CliGnu.known w && CliCanonical.aliasLong w) then n
    else (CliGnu.arity w).getD n

theorem unwrap {T : Type} (x : Option T) (n : T) :
    core.option.Option.unwrap_or x n = x.getD n := by cases x <;> rfl

theorem gnu (d : Driver) (w : Str) :
    scan.gnu_long d w = ok (gnuWidth d w) := by
  have flags : 1#u8 ||| 4#u8 = 5#u8 := by decide +kernel
  simp only [scan.gnu_long, nativeEntry, scan.native_operand,
    bald_args_spelling.known_gnu_long_option, CliGnu.recognize, CliCanonical.aliasLookup,
    bald_args_spelling.scan.gnu_operands, CliGnu.operands, gnuWidth, declaration, pe, bind_ok, Aeneas.Std.lift, flags]
  cases Tables.native false w with
  | none =>
    simp [unwrap]
    split <;> rfl
  | some pair =>
    rcases pair with ⟨n, m⟩
    simp [unwrap, Option.filter]
    split_ifs <;> simp_all

end CliWidths
