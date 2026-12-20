import RelrWords

/-! Convert the actual eight-byte chunks into the codec's little-endian
words, account for the initial reservation, and start the iterator. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.Reader
open RustDecode

abbrev bytes (s : Slice Std.U8) := s.val.map UScalar.val

private theorem byIndex (n : Nat) (xs : List Nat) :
    readWords 8 false n xs = List.ofFn fun i : Fin n => value ((xs.drop (i.val * 8)).take 8) := by
  induction n generalizing xs with
  | zero => simp [readWords]
  | succ n ih =>
    rw [readWords, List.ofFn_succ, ih]
    simp [order, List.drop_drop, Nat.succ_mul, Nat.add_comm]

private theorem chunks (s : Slice Std.U8) :
    ∃ (ws : Slice Chunk) (rest : Slice Std.U8),
      core.slice.Slice.as_chunks 8#usize s = ok (ws, rest) ∧
      ws.val.length = s.val.length / 8 ∧ rest.val.length = s.val.length % 8 ∧
      numbers ws.val = readWords 8 false (s.val.length / 8) (bytes s) := by
  rw [core.slice.Slice.as_chunks, ite_eq_right (by decide)]
  dsimp only
  refine ⟨_, _, rfl, ?_, ?_, ?_⟩
  · simp
  · simp; omega
  · rw [byIndex]
    simp [numbers, List.map_ofFn, Function.comp_def, wordValue, bytes,
      List.map_take, List.map_drop]

private theorem capacity (s : Slice Std.U8) (ws : Slice Chunk)
    (len : ws.val.length = s.val.length / 8) :
    ∃ k, (ws.len * 8#usize : Result Std.Usize) = ok k := by
  change ∃ k, UScalar.tryMk .Usize (ws.len.val * (8#usize).val) = ok k
  have good : UScalar.check_bounds .Usize (ws.len.val * (8#usize).val) := by
    apply (UScalar.check_bounds_eq_inBounds _ _).mpr
    have h := UScalar.hSize s.len
    simp only [Slice.len_val, Slice.length, show (8#usize).val = 8 by simp, len] at *
    rw [UScalar.size_def] at h
    omega
  unfold UScalar.tryMk UScalar.tryMkOpt
  rw [dite_eq_left good]; exact ⟨_, rfl⟩

private theorem splitFirst (s : Slice Chunk) (a : Chunk) (xs : List Chunk)
    (eq : s.val = a :: xs) :
    ∃ t : Slice Chunk, core.slice.Slice.split_first s = ok (some (a, t)) ∧ t.val = xs := by
  unfold core.slice.Slice.split_first
  split
  · simp_all
  · rename_i b ys he
    rw [he] at eq
    cases eq
    exact ⟨_, rfl, by simp⟩

theorem table (s : Slice Std.U8) :
    Outcome (decode.decode s) (readIncremental (bytes s)) (peak (s.val.length / 8)) := by
  obtain ⟨ws, rest, split, len, remLen, data⟩ := chunks s
  have restEmpty : rest.val = [] ↔ s.val.length % 8 = 0 := by rw [← remLen, List.length_eq_zero_iff]
  unfold decode.decode readIncremental
  simp only [split, bind_ok, bytes, List.length_map]
  by_cases aligned : s.val.length % 8 = 0
  case neg =>
    left
    refine ⟨none, ?_, by rw [ite_eq_right aligned]; rfl, by simp⟩
    simp [restEmpty, aligned, core.option.Try.branch, core.option.FromResidual.from_residual]
  rw [ite_eq_left aligned]
  simp [restEmpty, aligned, core.option.Try.branch]
  unfold bytes at data
  rw [← data, ← len]
  cases eq : ws.val with
  | nil =>
    have stop : core.slice.Slice.split_first ws = ok none := by
      unfold core.slice.Slice.split_first
      split <;> simp_all
    left
    exact ⟨some (alloc.vec.Vec.new Std.U64), by simp [stop], rfl, by simp⟩
  | cons a xs =>
    obtain ⟨tail, first, restEq⟩ := splitFirst ws a xs eq
    have init : decode.Cursor.Insts.CoreDefaultDefault.default = ok none := by
      simp [decode.Cursor.Insts.CoreDefaultDefault.default]
    simp [first, init, numbers]
    rcases read none a (numbers xs) with ⟨bad, reject⟩ |
      ⟨base, bits, cursor, n, good, _, _, _, _, singleton, accepted⟩
    · left
      refine ⟨none, ?_, by rw [show cursorVal none = none from rfl] at reject; exact reject.symm, by simp⟩
      simp [bad]
    · obtain ⟨k, reserve⟩ := capacity s ws len
      let out := alloc.vec.Vec.new Std.U64
      obtain ⟨v, store, placed⟩ := push out base (by unfold out; simp; scalar_tac)
      have one : v.val = [base] := by rw [placed]; rfl
      have result := words tail 0 (some cursor) v xs (by simpa using restEq)
      rw [singleton rfl] at accepted
      change checked none _ = _ at accepted
      have wrap : lift (Std.Usize.wrapping_mul ws.len 8#usize) = ok (Std.Usize.wrapping_mul ws.len 8#usize) := rfl
      simp [*, alloc.vec.Vec.with_capacity,
        SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
      unfold out at store
      rw [store, bind_ok]
      simpa [cursorVal, values, one, peak, Function.comp_def] using result

end Relr.Extracted.Reader
