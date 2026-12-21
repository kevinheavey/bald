import CliWasmSeek

/-! Before asking which native grammar applies, the early pass checks
for a raw spelling. This check may find a hidden selector, but cannot
discard one whose head and optional operand survive grouping. -/
open Aeneas Aeneas.Std Result ControlFlow bald_driver_options
open bald_driver_options.bald_driver_option_bounds CliDriver.Extracted
namespace CliWasm

def raw : List Str → Bool
  | [] => false
  | w :: ws => marker w ws.head? || raw ws

theorem noSuffix (ws : List Str) (miss : raw ws = false) (n : Nat) :
    raw (ws.drop n) = false := by
  induction n generalizing ws with
  | zero => simpa using miss
  | succ n ih =>
    cases ws with
    | nil => simp [raw]
    | cons w ws => exact ih _ (Bool.or_eq_false_iff.mp miss).2

theorem noPrefix (w : Str) (ws : List Str) (miss : marker w ws.head? = false) (n : Nat) :
    marker w (ws.take n).head? = false := by
  cases n with
  | zero => simp [marker] at miss ⊢; tauto
  | succ n => cases ws <;> exact miss

theorem candidate (args : Slice Str) (i : Std.Usize) (w : Str) (ws : List Str)
    (tail : args.val.drop i.val = w :: ws) (inside : i.val < args.val.length) :
    ∃ j, i + 1#usize = ok j ∧ args.val.drop j.val = ws ∧
      wasm.candidate args i = ok (marker w ws.head?) := by
  obtain ⟨r,_,inc,hs,_⟩ := bounds i (Slice.len args) 0#usize inside
  have head : args.val[i.val]? = some w := by rw [← List.head?_drop, tail]; rfl
  have rest : args.val.drop r.start.val = ws := by rw [hs, ← List.drop_drop, tail]; rfl
  have after : args.val[r.start.val]? = ws.head? := by rw [← List.head?_drop, rest]
  refine ⟨_, inc, rest, ?_⟩
  simp [wasm.candidate, Slice.index_usize, head, inc, peek, after, spelling]

theorem possibleFrom (args : Slice Str) (i : Std.Usize) (ws : List Str)
    (tail : args.val.drop i.val = ws) :
    wasm.possible_loop args i = ok (raw ws) := by
  induction ws generalizing i with
  | nil =>
    have len := congrArg List.length tail
    simp only [List.length_drop, List.length_nil] at len
    have out : ¬i.val < args.val.length := by omega
    unfold wasm.possible_loop
    rw [loop.eq_1]
    simp [wasm.possible_loop.body, UScalar.lt_equiv, out, raw]
  | cons w ws ih =>
    have len := congrArg List.length tail
    simp only [List.length_drop, List.length_cons] at len
    have inside : i.val < args.val.length := by omega
    obtain ⟨j,inc,rest,read⟩ := candidate args i w ws tail inside
    specialize ih j rest
    unfold wasm.possible_loop at ih ⊢
    rw [loop.eq_1]
    cases m : marker w ws.head? <;>
      simp [wasm.possible_loop.body, UScalar.lt_equiv, inside, read, m, inc, raw]
    simpa [wasm.possible_loop.body, UScalar.lt_equiv] using ih

theorem possible (args : Slice Str) : wasm.possible args = ok (raw args.val) :=
  possibleFrom args 0#usize _ (by simp)

end CliWasm
