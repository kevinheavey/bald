import CliWasmWords
import CliCursorRefines

/-! The WebAssembly cursor computes just the next boundary. Check its
loop body against the extracted option iterator with the WebAssembly
arity, so the same cut and monotonicity theorems apply to both scans. -/
open Aeneas Aeneas.Std Result ControlFlow CliGroups bald_driver_options
open bald_driver_options.bald_driver_option_bounds CliDriver.Extracted
namespace CliWasm

def width (w : Str) : Std.Usize := core.convert.num.FromUsizeBool.from (separate w)

def arity (word : String → Str) : Arity := fun x _ => if separate (word x) then 1 else 0

private local instance widths : scan.Arity Unit where
  count _ w _ := ok (width w)

theorem count (word : String → Str) (x : String) (y : Option String) :
    ∃ n : Std.Usize, scan.operand_count .Native (word x) (y.map word) = ok n ∧ n.val = arity word x y := by
  refine ⟨width (word x), rfl, ?_⟩
  unfold width arity
  cases separate (word x) <;> rfl

theorem peek (args : Slice Str) (i : Std.Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice _) args i =
      ok (args.val.drop i.val).head? := by
  rw [List.head?_drop]
  simp [core.slice.Slice.get]

theorem sameStep (args : Slice Str) (i t : Std.Usize) (bound : t.val ≤ args.val.length) :
    wasm.seek_loop.body args t i = scan.Options.seek_loop.body args .Native t i := by
  by_cases go : i.val < t.val
  · have inside : i.val < args.val.length := by omega
    cases tail : args.val.drop i.val with
    | nil =>
      have len := congrArg List.length tail
      simp at len
      omega
    | cons w ws =>
      by_cases h : w = toStr "--"
      · subst w
        have call := CliDriver.Extracted.stop ⟨args,i,.Native⟩ ws tail
        unfold advance at call
        simp [wasm.seek_loop.body, scan.Options.seek_loop.body, UScalar.lt_equiv, go, call, wasm.next,
          peek, tail, core.option.Try.branch, core.option.Option.is_none]
      · obtain ⟨vs,j,call,_,size,_⟩ := owned ⟨args,i,.Native⟩ w ws (width w) tail h rfl
        obtain ⟨r,read,_,start,finish⟩ := bounds i (Slice.len args) (width w) inside
        have len := congrArg List.length tail
        simp only [List.length_drop, List.length_cons] at len
        have eq : j = r.end := by
          apply UScalar.eq_of_val_eq
          change r.end.val = r.start.val + min (width w).val (args.val.length - r.start.val) at finish
          simp only at size
          omega
        unfold advance at call
        unfold width at read
        simp [wasm.seek_loop.body, scan.Options.seek_loop.body, UScalar.lt_equiv, go, call, wasm.next,
          peek, tail, core.option.Try.branch, core.option.Option.is_none, h, takes, lift, read, eq]

  · simp [wasm.seek_loop.body, scan.Options.seek_loop.body, UScalar.lt_equiv, go]

theorem seek (args : Slice Str) (i t : Std.Usize) (bound : t.val ≤ args.val.length) :
    wasm.seek args i t = scan.Options.seek args .Native i t := by
  unfold wasm.seek scan.Options.seek wasm.seek_loop scan.Options.seek_loop
  simp only [sameStep args _ _ bound]

theorem reach (word : String → Str) (sep : ∀ x, word x = toStr "--" ↔ x = "--")
    (args : Slice Str) (ws : List String) (full : args.val = ws.map word)
    (target : Std.Usize) (bound : target.val < args.val.length) (start : Std.Usize)
    (ready : Ready target.val args.val.length (cuts 0 (split (arity word) ws).options) start.val) :
    ∃ answer i, wasm.seek args start target = ok (answer, i) ∧
      (answer = true ↔ target.val ∈ cuts 0 (split (arity word) ws).options) ∧
      Ready target.val args.val.length (cuts 0 (split (arity word) ws).options) i.val := by
  rw [seek _ _ _ (Nat.le_of_lt bound)]
  exact seek_again word (arity word) sep .Native (count word) args ws full target bound start ready

end CliWasm
