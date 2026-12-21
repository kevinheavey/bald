import CliWasmRefines

/-! Relate the spelling prefilter and the grammar callback to the two
groupings of the whole command line. A known program flavor suppresses
both callbacks. A BFD program cannot switch into the Wasm grammar. -/
open Aeneas Aeneas.Std Result CliGroups CliDriver.Extracted bald_driver_options
open bald_driver_options.bald_args_spelling.program
namespace CliWasm

variable {σ : Type} [scan.Arity σ] {G B : Type}
    (test : core.ops.function.FnOnce G Unit Driver) (g : G)
    (check : core.ops.function.FnOnce B Unit Bool) (b : B)

theorem classify (word : String → Str) (native : Arity) (d : Driver)
    (sep : ∀ x, word x = toStr "--" ↔ x = "--")
    (nativeCount : ∀ x (y : Option String), ∃ n : Std.Usize,
      scan.operand_count d (word x) (y.map word) = ok n ∧ n.val = native x y)
    (args : Slice Str) (ws : List String) (full : args.val = ws.map word)
    (grammar : test.call_once g () = ok d) :
    scan.wasm_options test args g = ok (detect word native ws) := by
  rw [scan.wasm_options, possible, bind_ok, full]
  cases miss : raw (ws.map word) with
  | false => simp [detect, absent word _ native ws miss]
  | true =>
    simp only [ite_true, grammar, bind_ok]
    have ready : Ready 0 args.val.length (cuts 0 (split (arity word) ws).options) 0 :=
      ⟨Nat.zero_le _, .inl (initial _ _), fun _ _ _ => Nat.zero_le _⟩
    exact walk word native d sep nativeCount args ws full ws 0#usize 0#usize
      (by simp) (by simpa using full) ready

def named : Flavor → Bool
  | .Wasm => true
  | _ => false

theorem explicit (args : Slice Str) (f : Flavor) :
    scan.wasm_selected check test args (some f) b g = ok (named f) := by
  cases f <;> rfl

theorem bfd (args : Slice Str) (hit : check.call_once b () = ok true) :
    scan.wasm_selected check test args none b g = ok false := by
  simp [scan.wasm_selected, hit]

theorem noMarker (args : Slice Str) (h : raw args.val = false) :
    scan.wasm_options test args g = ok false := by
  simp [scan.wasm_options, possible, h]

end CliWasm
