import CliCommon
import CliByteBoundary

/-! Numeric lookahead owns the original word, even if a later range or
radix check will reject the value. No numeric conversion happens here. -/
open Aeneas Aeneas.Std Result bald_args_spelling bald_args_spelling.scan CliDriver
namespace CliNumeric

set_option maxHeartbeats 1800000

attribute [local implicit_reducible] Str

theorem splitDigits (s : Str) (edges : AsciiEdges s) :
    ∃ r d, auto_radix_digits s = ok (r, d) ∧
      (r.val, (Slice.val d).map UScalar.val) = radix ((Slice.val s).map UScalar.val) := by
  match hs : Slice.val s with
  | [] | [_] =>
    refine ⟨10#u32, s, ?_, by rw [hs]; rfl⟩
    simp [auto_radix_digits, core.str.Str.as_bytes, UScalar.le_equiv, hs]
  | a :: b :: bs =>
    have atB : (Slice.val s)[1]? = some b := by simp [hs]
    simp [auto_radix_digits, core.str.Str.as_bytes, UScalar.le_equiv, hs, Slice.index_usize]
    split
    · have afterA := edges 0 48#u8 (by simp [hs]; rfl) (by decide)
      split
      case h_6 =>
        rename_i h120 h88 h98 h66 h111
        have misses : b.val ≠ 120 ∧ b.val ≠ 88 ∧ b.val ≠ 98 ∧ b.val ≠ 66 ∧ b.val ≠ 111 :=
          ⟨fun h => h120 (UScalar.eq_of_val_eq h), fun h => h88 (UScalar.eq_of_val_eq h),
           fun h => h98 (UScalar.eq_of_val_eq h), fun h => h66 (UScalar.eq_of_val_eq h),
           fun h => h111 (UScalar.eq_of_val_eq h)⟩
        simp [core.str.Str.split_at, afterA, hs, radix, misses]
        rfl
      all_goals
        have afterB := edges 1 _ atB (by decide)
        simp [core.str.Str.split_at, afterB, hs, radix]
        rfl
    · rename_i ne
      have different : a.val ≠ 48 := fun h => ne (UScalar.eq_of_val_eq h)
      simp [radix, different, hs]

private abbrev closure := thread_count_operand.closure.Insts.CoreOpsFunctionFnMutTupleU8Bool

private theorem check (r : Std.U32) (x : Std.U8) :
    closure.call_mut r x = ok (digit r.val x.val, r) := by
  have eq : r = 16#u32 ↔ r.val = 16 :=
    ⟨by rintro rfl; rfl, fun h => UScalar.eq_of_val_eq h⟩
  simp [thread_count_operand.closure.Insts.CoreOpsFunctionFnMutTupleU8Bool.call_mut,
    core.num.U8.is_ascii_digit, core.num.U8.is_ascii_hexdigit, digit, decimal, eq]
  split <;> simp_all
  split <;> simp_all

private theorem threads (s : Str) (edges : AsciiEdges s) :
    thread_count_operand s = ok (if numericBytes ((Slice.val s).map UScalar.val) then some s else none) := by
  obtain ⟨r, d, read, spec⟩ := splitDigits s edges
  have all := core.str.iter.IteratorBytes.all_eq closure ⟨Slice.val d⟩ r _ (check r)
  unfold thread_count_operand
  rw [read, bind_ok]
  simp only [core.str.Str.is_empty, core.str.Str.bytes, bind_ok]
  change Aeneas.Std.bind
    (if (Slice.val d).isEmpty then ok false else
      Aeneas.Std.bind (core.str.iter.IteratorBytes.all closure ⟨Slice.val d⟩ r)
        (fun pair => ok pair.1))
    (fun good => core.bool.Bool.then_some good s) = _
  rw [all]
  simp only [bind_ok, numericBytes, ← spec, List.all_map, List.isEmpty_map,
    core.bool.Bool.then_some]
  cases (Slice.val d).isEmpty <;> simp [Function.comp_def]

private theorem small (s : Str) :
    g_operand s = ok (if ((Slice.val s).map UScalar.val).head?.any decimal then some s else none) := by
  simp only [g_operand, core.str.Str.as_bytes, core.slice.Slice.first, bind_ok, List.head?_map]
  cases (Slice.val s).head? <;> simp [core.num.U8.is_ascii_digit, core.bool.Bool.then_some, decimal]

/-- Both lookaheads are total and preserve the original spelling.
The size premise is the domain of the fork's string conversion. -/
theorem lookahead (s : String) (h : s.toByteArray.size ≤ Std.U32.max) :
    thread_count_operand (toStr s h) = ok (if numeric s then some (toStr s h) else none) ∧
    g_operand (toStr s h) = ok (if smallData s then some (toStr s h) else none) := by
  rw [threads _ (ascii_edges s h), small, values]
  exact ⟨rfl, rfl⟩

end CliNumeric
