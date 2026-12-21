import CliWasm

/-! The native cursor always advances. The destination cursor only
moves when there is a possible selector. If it skips over a marker
it is already at the first possible match for the next iteration. -/
open Aeneas Aeneas.Std Result CliGroups CliDriver.Extracted bald_driver_options
open bald_driver_options.bald_driver_option_bounds
namespace CliWasm

variable {σ : Type} [scan.Arity σ]

private theorem tick (args : Slice Str) (d : Driver) (i j next cursor : Std.Usize) (w : Str)
    (vs : Slice Str) (hit : Bool) (inside : i.val < args.val.length)
    (read : advance ⟨args,i,d⟩ = ok (some (w,vs), ⟨args,next,d⟩))
    (search : wasm.seek args j i = ok (hit,cursor)) :
    scan.wasm_options_loop args d i j =
      if marker w vs.val.head? && hit then ok true
      else scan.wasm_options_loop args d next (if marker w vs.val.head? then cursor else j) := by
  unfold advance at read
  have group : scan.wasm_group ⟨args,i,d⟩ = ok (some (marker w vs.val.head?,next)) := by
    simp [scan.wasm_group, read, core.option.Try.branch, core.slice.Slice.first, spelling]
  unfold scan.wasm_options_loop
  rw [loop.eq_1]
  cases m : marker w vs.val.head? <;> cases hit <;>
    simp [scan.wasm_options_loop.body, UScalar.lt_equiv, inside, group, m, search]

variable (word : String → Str) (native : Arity) (d : Driver)
    (sep : ∀ x, word x = toStr "--" ↔ x = "--")
    (nativeCount : ∀ x (y : Option String), ∃ n : Std.Usize,
      scan.operand_count d (word x) (y.map word) = ok n ∧ n.val = native x y)

include sep nativeCount in
theorem walk (args : Slice Str) (ws : List String) (full : args.val = ws.map word)
    (rest : List String) (i j : Std.Usize) (valid : i.val ≤ args.val.length)
    (tail : args.val.drop i.val = rest.map word)
    (ready : Ready i.val args.val.length (cuts 0 (split (arity word) ws).options) j.val) :
    scan.wasm_options_loop args d i j =
      ok (joint word (cuts 0 (split (arity word) ws).options) i.val (split native rest).options) := by
  induction rest using split.induct native generalizing i j with
  | case1 =>
    have len := congrArg List.length tail
    simp only [List.length_drop, List.map_nil, List.length_nil] at len
    have out : ¬ i.val < args.val.length := by omega
    unfold scan.wasm_options_loop
    rw [loop.eq_1, split]
    simp [scan.wasm_options_loop.body, UScalar.lt_equiv, out, joint, groups]
  | case2 xs =>
    have len := congrArg List.length tail
    simp only [List.length_drop, List.length_map, List.length_cons] at len
    have inside : i.val < args.val.length := by omega
    rw [List.map_cons, (sep "--").mpr rfl] at tail
    have ended := CliDriver.Extracted.stop ⟨args,i,d⟩ _ tail
    unfold advance at ended
    unfold scan.wasm_options_loop
    rw [loop.eq_1, CliGroups.stop]
    simp [scan.wasm_options_loop.body, UScalar.lt_equiv, inside, scan.wasm_group, ended, joint, groups,
      core.option.Try.branch, core.option.FromResidual.from_residual]
  | case3 x xs head n ih =>
    have len := congrArg List.length tail
    simp only [List.length_drop, List.length_map, List.length_cons] at len
    have inside : i.val < args.val.length := by omega
    obtain ⟨width, count, size⟩ := nativeCount x xs.head?
    rw [← List.head?_map] at count
    rw [List.map_cons] at tail
    obtain ⟨vs,next,read,ownedValues,endAt,remaining⟩ :=
      CliDriver.Extracted.owned ⟨args,i,d⟩ _ _ width tail (mt (sep x).mp head) count
    simp only [size, List.length_map] at endAt
    rw [size, ← List.map_drop] at remaining
    rw [size, ← List.map_take] at ownedValues
    obtain ⟨hit,cursor,search,answer,after⟩ := reach word sep args ws full i inside j ready
    rw [tick args d i j next cursor _ vs hit inside read search, ownedValues, List.head?_map,
      split, ite_eq_right head]
    have endIndex : next.val = i.val + 1 + min n xs.length := endAt
    have bound : next.val ≤ args.val.length := by omega
    have moved : i.val ≤ next.val := by omega
    have cont := ih next j bound remaining (ready.later moved)
    have skip := ih next cursor bound remaining (after.later moved)
    have flag : decide (i.val ∈ cuts 0 (split (arity word) ws).options) = hit :=
      Bool.eq_iff_iff.mpr (by simp [answer])
    simp only [joint, groups, List.any_cons, List.length_take, flag, qualifies]
    simp only [joint, endIndex, qualifies] at cont skip
    cases marker (word x) ((xs.take n).head?.map word) <;> cases hit <;> simp [cont, skip, n]

end CliWasm
