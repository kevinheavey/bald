import CliDarwinMarker
import CliDarwinHeads
import CliCursorRefines
import IteratorStream

/-! Check the marker prefilter and both forward cursors. The ld iterator
visits every ld group, while the destination cursor advances only for
marker spellings. Its position remains valid after an overshoot. -/
open Aeneas Aeneas.Std Result CliGroups CliDriver.Extracted bald_driver_options
open core.iter.traits.iterator IteratorStream
namespace CliDarwin

variable {σ : Type} [scan.Arity σ]

private theorem tick (args : Slice Str) (i j next cursor : Std.Usize) (w : Str)
    (vs : Slice Str) (hit : Bool) (inside : i.val < args.val.length)
    (read : advance ⟨args,i,.Ld⟩ = ok (some (w,vs), ⟨args,next,.Ld⟩))
    (seek : scan.Options.seek args .Macho j i = ok (hit,cursor)) :
    scan.macho_options_loop args i j =
      if marker w && hit then ok true
      else scan.macho_options_loop args next (if marker w then cursor else j) := by
  unfold advance at read
  unfold scan.macho_options_loop
  rw [loop.eq_1]
  cases m : marker w <;> cases hit <;>
    simp [scan.macho_options_loop.body, UScalar.lt_equiv, inside, read, spelling, m, seek]

variable (word : String → Str) (ld macho : Arity)
    (sep : ∀ x, word x = toStr "--" ↔ x = "--")
    (ldCount : ∀ x (y : Option String), ∃ n : Std.Usize,
      scan.operand_count .Ld (word x) (y.map word) = ok n ∧ n.val = ld x y)
    (macCount : ∀ x (y : Option String), ∃ n : Std.Usize,
      scan.operand_count .Macho (word x) (y.map word) = ok n ∧ n.val = macho x y)

include sep ldCount macCount in
theorem walk (args : Slice Str) (ws : List String) (full : args.val = ws.map word)
    (rest : List String) (i j : Std.Usize) (valid : i.val ≤ args.val.length)
    (tail : args.val.drop i.val = rest.map word)
    (ready : Ready i.val args.val.length (cuts 0 (split macho ws).options) j.val) :
    scan.macho_options_loop args i j =
      ok (joint word (cuts 0 (split macho ws).options) i.val (split ld rest).options) := by
  induction rest using split.induct ld generalizing i j with
  | case1 =>
    have len := congrArg List.length tail
    simp only [List.length_drop, List.map_nil, List.length_nil] at len
    have out : ¬ i.val < args.val.length := by omega
    unfold scan.macho_options_loop
    rw [loop.eq_1, split]
    simp [scan.macho_options_loop.body, UScalar.lt_equiv, out, joint, indexed]
  | case2 xs =>
    have len := congrArg List.length tail
    simp only [List.length_drop, List.length_map, List.length_cons] at len
    have inside : i.val < args.val.length := by omega
    rw [List.map_cons, (sep "--").mpr rfl] at tail
    have ended := CliDriver.Extracted.stop ⟨args,i,.Ld⟩ _ tail
    unfold advance at ended
    unfold scan.macho_options_loop
    rw [loop.eq_1, CliGroups.stop]
    simp [scan.macho_options_loop.body, UScalar.lt_equiv, inside, ended, joint, indexed]
  | case3 x xs head n ih =>
    have len := congrArg List.length tail
    simp only [List.length_drop, List.length_map, List.length_cons] at len
    have inside : i.val < args.val.length := by omega
    obtain ⟨width, count, size⟩ := ldCount x xs.head?
    rw [← List.head?_map] at count
    rw [List.map_cons] at tail
    obtain ⟨vs, next, read, _, endAt, remaining⟩ :=
      CliDriver.Extracted.owned ⟨args,i,.Ld⟩ _ _ width tail (mt (sep x).mp head) count
    simp only [size, List.length_map] at endAt
    rw [size, ← List.map_drop] at remaining
    obtain ⟨hit,cursor,search,answer,after⟩ :=
      seek_again word macho sep .Macho macCount args ws full i inside j ready
    rw [tick args i j next cursor _ vs hit inside read search, split, ite_eq_right head]
    have endIndex : next.val = i.val + 1 + min n xs.length := endAt
    have bound : next.val ≤ args.val.length := by omega
    have moved : i.val ≤ next.val := by omega
    have stillReady := ready.later moved
    have newReady := after.later moved
    have cont := ih next j bound remaining stillReady
    have skip := ih next cursor bound remaining newReady
    have flag : decide (i.val ∈ cuts 0 (split macho ws).options) = hit :=
      Bool.eq_iff_iff.mpr (by simp [answer])
    simp only [joint, indexed, List.any_cons, List.length_take, flag]
    simp only [joint, endIndex] at cont skip
    cases marker (word x) <;> cases hit <;> simp [cont, skip, n]

include sep ldCount macCount in
theorem classify (args : Slice Str) (ws : List String) (full : args.val = ws.map word) :
    scan.macho_options args = ok (detect word ld macho ws) := by
  let test := scan.macho_options.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared3StrBool
  have call (a : Str) : test.call_mut () a = ok (marker a, ()) := by
    simp [test, scan.macho_options.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared3StrBool.call_mut,
      spelling]
  obtain ⟨j,result⟩ := IteratorStream.any (IteratorSliceIter Str) test () marker call (IteratorStream.slice args)
  unfold scan.macho_options core.slice.Slice.iter core.slice.iter.IteratorSliceIter.any
  rw [bind_ok, result, bind_ok, full]
  cases miss : (ws.map word).any marker with
  | false => simp [detect, silent word _ ld ws miss]
  | true =>
    have ready : Ready 0 args.val.length (cuts 0 (split macho ws).options) 0 :=
      ⟨Nat.zero_le _, .inl (initial _ _), fun _ _ _ => Nat.zero_le _⟩
    exact walk word ld macho sep ldCount macCount args ws full ws 0#usize 0#usize
      (by simp) (by simpa using full) ready

end CliDarwin
