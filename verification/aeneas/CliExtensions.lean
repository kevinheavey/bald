import CliSortedExact
import CliNativeExact

/-! A native entry owns one following word with two dashes. With
one dash it needs an alias bit or a recognized long alias. In native
mode a spelling accepted by the COFF table still wins in that case. -/
open Aeneas Aeneas.Std Result CliText CliSorted

namespace CliWidths
set_option maxHeartbeats 1600000
attribute [local implicit_reducible] Str

def isNative : Driver → Bool
  | .Native => true
  | _ => false

theorem differs (d : Driver) :
    core.cmp.PartialEq.ne.trait_default Driver.Insts.CoreCmpPartialEqDriver d .Native = ok (!isNative d) := by
  cases d <;> simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    Driver.Insts.CoreCmpPartialEqDriver.eq, Discriminant.read_discriminant, Driver.read_discriminant, isNative]

variable {σ : Type} [Tables σ]

def nativeAliasOwns (d : Driver) (w : Str) : Bool :=
  match lookup NATIVE_NAMES NATIVE (longName w) with
  | none => false
  | some single =>
    (bytes (toStr "--")).isPrefixOf (bytes w) ||
      (single || CliCanonical.aliasLong w) && !(isNative d && Tables.coff.accepts true w)

theorem nativeOperand (d : Driver) (w : Str) :
    scan.native_operand d w = ok (nativeAliasOwns d w) := by
  have hit := matchSchema .Coff w rfl
  have empty (b : Bool) (a : Matched) : (if b then some a else none).isNone = !b := by cases b <;> rfl
  simp only [scan.native_operand, key, bind_ok, find nativeGood, result, nativeAliasOwns, starts, differs,
    CliCanonical.aliasLookup, hit, Tables.map, folded]
  cases entry : lookup NATIVE_NAMES NATIVE (longName w) with
  | none => rfl
  | some single =>
    cases single <;> cases h : (bytes (toStr "--")).isPrefixOf (bytes w) <;> cases a : CliCanonical.aliasLong w <;>
      cases n : isNative d <;> simp [core.option.Option.is_none]

    all_goals exact empty (Tables.coff.accepts true w) ⟨Tables.coff.short true w⟩

end CliWidths
