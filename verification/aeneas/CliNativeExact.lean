import CliSchema
import CliCanonical

/-! Prefer an exact entry. In native mode, a COFF name has zero
width before considering whether a one-dash alias could be expanded. -/
open Aeneas Aeneas.Std Result CliText
open core.str.iter core.iter.traits.iterator
namespace CliWidths
attribute [local implicit_reducible] Str

variable {σ : Type} [Tables σ]

def Tables.native (coff : Bool) (w : Str) : Option (Std.Usize × Std.U8) :=
  match Tables.combined.entry false (bytes w) with
  | some pair => some pair
  | none =>
    if coff && Tables.coff.accepts true w then some (0#usize, 0#u8)
    else if CliCanonical.aliasLong w then Tables.combined.entry false (45#u8 :: bytes w) else none

theorem addDash (coff : Bool) (w : Str) :
    scan.native_exact.closure.closure.Insts.CoreOpsFunctionFnOnceTupleOptionPairUsizeU8.call_once coff w () =
      ok (Tables.combined.entry false (45#u8 :: bytes w)) := by
  unfold scan.native_exact.closure.closure.Insts.CoreOpsFunctionFnOnceTupleOptionPairUsizeU8.call_once
  simp [GNU, core.iter.sources.once.make, core.str.Str.bytes, Iterator.chain.default]
  exact Tables.combined.dashed w

theorem fallbackEntry (coff : Bool) (w : Str) :
    scan.native_exact.closure.Insts.CoreOpsFunctionFnOnceTupleOptionPairUsizeU8.call_once coff w () =
      ok (if coff && Tables.coff.accepts true w then some (0#usize,0#u8)
        else if CliCanonical.aliasLong w then Tables.combined.entry false (45#u8 :: bytes w) else none) := by
  have hit := matchSchema .Coff w rfl
  cases coff <;> cases a : CliCanonical.aliasLong w <;> cases c : Tables.coff.accepts true w <;>
    simp [scan.native_exact.closure.Insts.CoreOpsFunctionFnOnceTupleOptionPairUsizeU8.call_once, hit,
      Tables.map, folded, a, c, CliCanonical.aliasLookup, core.option.Option.is_some,
      core.bool.Bool.then, core.option.OptionOption.flatten, addDash]

theorem nativeEntry (coff : Bool) (w : Str) :
    scan.native_exact coff w = ok (Tables.native coff w) := by
  simp [scan.native_exact, GNU, core.str.Str.bytes, Catalogue.find, Tables.native]
  cases Tables.combined.entry false (bytes w) <;>
    simp [core.option.Option.or_else, fallbackEntry]

end CliWidths
