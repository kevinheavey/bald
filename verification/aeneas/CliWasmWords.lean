import CliSpelling
import CliScan

/-! Which words are operands under the destination grammar? Long names
in the first table accept either one or two dashes. The second table
requires the exact spelling. Joined values do not claim another word. -/
open Aeneas Aeneas.Std Result bald_driver_options CliChoice.Extracted
namespace CliWasm

attribute [local implicit_reducible] Str
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

def names : List Str :=
  [toStr "Map", toStr "entry", toStr "mllvm", toStr "rpath", toStr "rsp-quoting", toStr "threads",
   toStr "trace-symbol", toStr "undefined", toStr "unresolved-symbols", toStr "wrap",
   toStr "allow-undefined-file", toStr "export", toStr "export-if-defined", toStr "keep-section",
   toStr "soname", toStr "features", toStr "library", toStr "library-path"]

def exactNames : List Str :=
  [toStr "-o", toStr "-O", toStr "-e", toStr "-u", toStr "-m", toStr "-L", toStr "-l", toStr "-z",
   toStr "-y", toStr "--output", toStr "--reproduce", toStr "--dependency-file", toStr "-dependency-file",
   toStr "--lto-O", toStr "--lto-CGO", toStr "--lto-adapter", toStr "--cache", toStr "--lto-partitions",
   toStr "--thinlto-cache-policy", toStr "--thinlto-prefix-replace", toStr "--thinlto-object-suffix-replace",
   toStr "--lto-obj-path", toStr "--lto-library", toStr "--lto-backend", toStr "--thinlto-cache-dir",
   toStr "--global-base", toStr "--error-limit"]

def separate (w : Str) : Bool :=
  match CliSpelling.undash w with
  | none => false
  | some x => decide ((CliSpelling.undash x).getD x ∈ names) || decide (w ∈ exactNames)

theorem takes (w : Str) : bald_args_spelling.wasm.separate_value w = ok (separate w) := by
  cases hit : CliSpelling.undash w with
  | none => simp [bald_args_spelling.wasm.separate_value, separate, CliSpelling.strip, hit]
  | some x =>
    simp only [bald_args_spelling.wasm.separate_value, CliSpelling.strip, hit, bind_ok,
      core.option.Option.unwrap_or, lift, core.str.traits.PartialEqStr.eq, decide_eq_true_eq,
      ← distribute, separate]
    have both (s : Str) :
        (if listed s names then true else listed w exactNames) =
        (decide (s ∈ names) || decide (w ∈ exactNames)) := by
      rw [lookup, lookup]; cases decide (s ∈ names) <;> simp
    rw [← both]
    cases CliSpelling.undash x <;> rfl

def marker (w : Str) (v : Option Str) : Bool :=
  decide (w = toStr "-mwasm32" ∨ w = toStr "-mwasm64" ∨
    (w = toStr "-m" ∧ (v = some (toStr "wasm32") ∨ v = some (toStr "wasm64"))) ∨
    ((w = toStr "--flavor" ∨ w = toStr "-flavor") ∧ v = some (toStr "wasm")))

theorem spelling (w : Str) (v : Option Str) :
    bald_driver_option_bounds.wasm.marker w v = ok (marker w v) := by
  cases v <;>
    simp only [bald_driver_option_bounds.wasm.marker, core.str.traits.PartialEqStr.eq,
      decide_eq_true_eq, bind_ok, ← distribute, marker, Result.ok.injEq, Option.some.injEq] <;> grind (splits := 14)

end CliWasm
