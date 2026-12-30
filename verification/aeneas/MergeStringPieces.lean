import MergeStringPools
import WasmLinkMeaning
import LinkBytes

/-! A piece of a merged string is inside the pool, up to the zero that ends it. This is what stage `Numbers` asks for strings. -/
open Aeneas Aeneas.Std Result bald_wasm_strings LinkBytes
open WasmLink.Meaning (pieceSize)
namespace MergeStrings
variable {σ : Type} [Foreign σ] [Calls σ]

/-- Each place in some strings with a zero after each is in one of them, or at its zero. -/
theorem in_string : ∀ (ts : List Text) (n : Nat), n < (joined ts).length → ∃ (j : Nat) (t : Text) (d : Nat), ts[j]? = some t ∧ d ≤ t.length ∧ n = (joined (ts.take j)).length+d := by
  intro ts
  induction ts with
  | nil => intro n h; simp [joined] at h
  | cons t ts ih =>
    intro n h
    have cut : (joined (t :: ts)).length = t.length+1+(joined ts).length := by simp [joined]; omega
    by_cases first : n ≤ t.length
    · exact ⟨0, t, n, rfl, first, by simp [joined]⟩
    · obtain ⟨j, u, d, a, b, c⟩ := ih (n-(t.length+1)) (by omega)
      refine ⟨j+1, u, d, a, b, ?_⟩
      have : (joined ((t :: ts).take (j+1))).length = t.length+1+(joined (ts.take j)).length := by simp [joined]; omega
      omega

/-- After string `j` there is a zero. -/
theorem zero_after {ts : List Text} {j : Nat} {t : Text} (h : ts[j]? = some t) : (joined ts)[(joined (ts.take j)).length+t.length]? = some 0#u8 := by
  induction ts generalizing j with
  | nil => simp at h
  | cons u ts ih =>
    cases j with
    | zero =>
      have : u = t := by simpa using h
      subst this
      simp [joined]
    | succ j =>
      have := ih (j := j) (by simpa using h)
      have e : (joined ((u :: ts).take (j+1))).length = (u ++ [0#u8]).length+(joined (ts.take j)).length := by simp [joined]; omega
      rw [e, show joined (u :: ts) = (u ++ [0#u8]) ++ joined ts by simp [joined], Nat.add_assoc, List.getElem?_append_right (by omega)]
      simpa using this

/-- A piece ends at the first zero, so not after one that we know. -/
theorem size_le {b : ByteArray} {p m : Nat} (inside : p+m < b.size) (zero : b.get! (p+m) = 0) : pieceSize true b p ≤ m+1 := by
  unfold pieceSize
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases e : (List.range (b.size-p)).find? fun i => b.get! (p+i) == 0 with
  | none =>
    have := List.find?_eq_none.mp e m (List.mem_range.mpr (by omega))
    simp [zero] at this
  | some i =>
    obtain ⟨_, before⟩ := (List.find?_range_eq_some.mp e).2
    simp only [Option.map_some, Option.getD_some]
    by_contra far
    have := before m (by omega)
    simp [zero] at this

theorem get_zero {l : List Std.U8} {i : Nat} (h : l[i]? = some 0#u8) : (bytes l).get! i = 0 := by
  have lt := (List.getElem?_eq_some_iff.mp h).1
  have : (bytes l).data[i]? = some (raw 0#u8) := by
    have all : (bytes l).data = (l.map raw).toArray := by simp [bytes]
    rw [all, List.getElem?_toArray, List.getElem?_map, h]; rfl
  show (bytes l).data[i]! = 0
  rw [getElem!_def, this]; rfl

/-- **The piece at `offset` of a merged segment is in the pool,** from the address that Bald gives it. -/
theorem piece_ok {s : strings.Strings} {key : Key} {at_ : Std.Usize} {p : strings.Pieces} {pool : strings.Pool} {segment : List Std.U8} {base : Std.U64}
    (index : strings.PieceIndex.get s.index key = ok (some at_)) (pieces : s.pieces.val[at_.val]? = some p) (there : s.pools.val[p.pool.val]? = some pool)
    (based : pool.base = some base) (fits : base.val+pool.bytes.val.length ≤ Std.U64.max) (size : p.size.val = segment.length)
    (rows : RowsOf pool.bytes.val segment p.offsets) {offset : Std.U64} (inside : offset.val < segment.length) {r : Option Std.U64}
    (run : strings.Strings.address s key offset = ok r) :
    ∃ (a : Std.U64) (q : Nat), r = some a ∧ a.val = base.val+q ∧ q+pieceSize true (bytes segment) offset.val ≤ pool.bytes.val.length := by
  obtain ⟨ts, split, leads⟩ := address_ok index pieces there based fits size rows run
  obtain ⟨j, t, d, tj, le, offset_⟩ := in_string ts offset.val (by rw [← split.all]; exact inside)
  obtain ⟨o, a, holds, is_, a_⟩ := leads j t d tj le offset_
  have room : o.val+(t.length+1) ≤ pool.bytes.val.length := by
    have := congrArg List.length holds
    simp only [List.length_take, List.length_drop, List.length_append, List.length_singleton] at this
    omega
  have zero := zero_after tj
  rw [← split.all] at zero
  have piece : pieceSize true (bytes segment) offset.val ≤ (t.length-d)+1 := by
    have at_ : offset.val+(t.length-d) = (joined (ts.take j)).length+t.length := by omega
    refine size_le ?_ ?_
    · rw [at_, bytes_size]; exact (List.getElem?_eq_some_iff.mp zero).1
    · rw [at_]; exact get_zero zero
  exact ⟨a, o.val+d, is_, by omega, by omega⟩

#print axioms piece_ok
end MergeStrings
