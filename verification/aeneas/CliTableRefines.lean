import CliTable
import CliResponse

/-! Recover the POSIX response-file table from the extracted Rust constant
initializer. The processed prefix follows the byte classes, and the untouched
suffix still contains plain bytes. -/
open Aeneas Aeneas.Std Result ControlFlow bald_response_bytes bald_response_bytes.quoting
namespace CliResponse.Extracted

def kind : ByteKind → PosixByte
  | .plain => .Plain
  | .space => .Space
  | .syntax => .Syntax

def white (gnu : Bool) (n : Nat) : Bool :=
  decide (n = 9 ∨ n = 10 ∨ n = 13 ∨ n = 32 ∨ (gnu ∧ (n = 11 ∨ n = 12)))

def special (n : Nat) : Bool := decide (n = 34 ∨ n = 39 ∨ n = 92)

theorem whitespace (gnu : Bool) (b : Std.U8) :
    response_whitespace b gnu = ok (white gnu b.val) := by
  have limit : b.val < 256 := b.hBounds
  cases gnu
  · unfold response_whitespace
    simp only [Bool.false_eq_true, ↓reduceIte]
    split <;> try rfl
    rename_i h32 h9 h13 h10
    simp [white]
    exact ⟨fun h => h9 (UScalar.eq_of_val_eq h), fun h => h10 (UScalar.eq_of_val_eq h),
      fun h => h13 (UScalar.eq_of_val_eq h), fun h => h32 (UScalar.eq_of_val_eq h)⟩
  · have sub : 13#u8 - 9#u8 = ok 4#u8 := by rfl
    by_cases sp : b = 32#u8
    · subst b; rfl
    simp only [response_whitespace, ↓reduceIte, sp, lift, bind_ok, sub, white,
      UScalar.le_equiv, core.num.U8.wrapping_sub_val_eq, UScalar.size_def]
    have notspace : b.val ≠ 32 := fun h => sp (UScalar.eq_of_val_eq h)
    change ok (decide ((b.val + 247) % 256 ≤ 4)) = _
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp
    omega

private theorem special_eq (b : Std.U8) :
    (match b with
     | 34#uscalar => ok true
     | 39#uscalar => ok true
     | 92#uscalar => ok true
     | _ => ok false) = ok (special b.val) := by
  split <;> try rfl
  rename_i h34 h39 h92
  simp [special]
  exact ⟨fun h => h34 (UScalar.eq_of_val_eq h), fun h => h39 (UScalar.eq_of_val_eq h),
    fun h => h92 (UScalar.eq_of_val_eq h)⟩

private abbrev Table := Std.Array PosixByte 256#usize

private def Prefix (g : Bool) (n : Nat) (t : Table) :=
  ∀ j : Nat, j < 256 →
    t.val[j]? = some (if j < n then kind (byteKind g j) else .Plain)

private def store (g : Bool) (t : Table) (i : Std.Usize) : Result Table :=
  if white g i.val then t.update i .Space
  else if special i.val then t.update i .Syntax
  else ok t

private theorem stored (t : Table) (i : Std.Usize) (g : Bool)
    (small : i.val < 256) (inv : Prefix g i.val t) :
    ∃ u, store g t i = ok u ∧ Prefix g (i.val + 1) u := by
  have write (k : PosixByte) : t.update i k = ok (t.set i k) := by
    have spec := t.update_spec i k (by simpa using small)
    cases h : t.update i k <;> simp_all
  have put (k : PosixByte) (hk : kind (byteKind g i.val) = k) :
      Prefix g (i.val + 1) (t.set i k) := by
    intro j hj
    rw [Std.Array.set_val_eq, List.getElem?_set]
    by_cases h : i.val = j
    · subst j
      simp [small, hk]
    · simpa [h, show j < i.val + 1 ↔ j < i.val by omega] using inv j hj
  unfold store
  split
  · rename_i w
    exact ⟨_, write _, put _ (by simp [byteKind, show _ from of_decide_eq_true w, kind])⟩
  · rename_i w
    simp only [white, decide_eq_true_eq] at w
    split
    · rename_i s
      simp only [special, decide_eq_true_eq] at s
      exact ⟨_, write _, put _ (by simp [byteKind, w, s, kind])⟩
    · rename_i s
      simp only [special, decide_eq_true_eq] at s
      refine ⟨t, rfl, ?_⟩
      intro j hj
      by_cases h : i.val = j
      · subst j
        simpa [byteKind, w, s, kind] using inv i.val hj
      · simpa [show j < i.val + 1 ↔ j < i.val by omega] using inv j hj

private theorem len (t : Table) : (Slice.len (Std.Array.to_slice t)).val = 256 := by
  simp [Std.Array.to_slice]

private theorem fill (g : Bool) (fuel : Nat) (t : Table) (i : Std.Usize)
    (bound : i.val + fuel = 256) (inv : Prefix g i.val t) :
    ∃ u, classify_loop g t i = ok u ∧ Prefix g 256 u := by
  induction fuel generalizing t i with
  | zero =>
    have stop : ¬ i < Slice.len (Std.Array.to_slice t) := by rw [UScalar.lt_equiv, len]; omega
    refine ⟨t, ?_, by simpa [show i.val = 256 by omega] using inv⟩
    unfold classify_loop
    rw [loop.eq_1]
    simp only [classify_loop.body, lift, bind_ok, stop, ↓reduceIte]
  | succ fuel ih =>
    have small : i.val < 256 := by omega
    have go : i < Slice.len (Std.Array.to_slice t) := by rw [UScalar.lt_equiv, len]; exact small
    have cast : (UScalar.cast .U8 i).val = i.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt small
    obtain ⟨u, wrote, hu⟩ := stored t i g small inv
    have inc := Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac)
    have add : ∃ next, i + 1#usize = ok next ∧ next.val = i.val + 1 := by
      cases h : i + 1#usize <;> simp_all
    obtain ⟨next, add, hn⟩ := add
    obtain ⟨r, recs, hr⟩ := ih u next (by omega) (by rw [hn]; exact hu)
    refine ⟨r, ?_, hr⟩
    have tick : classify_loop.body g t i = ok (cont (u, next)) := by
      unfold store at wrote
      simp only [classify_loop.body, lift, bind_ok, go, ↓reduceIte, whitespace, cast]
      conv =>
        lhs
        arg 1
        arg 3
        arg 1
        equals ok (special i.val) =>
          rw [← cast]
          exact special_eq _
      simp only [bind_ok, wrote, add]
    unfold classify_loop at recs ⊢
    rw [loop.eq_1]
    simp only [tick, bind_ok, recs]

theorem table (g : Bool) (b : Std.U8) :
    posix_byte_kind g b = ok (kind (byteKind g b.val)) := by
  have init : Prefix g 0 (Std.Array.repeat 256#usize .Plain) := by
    intro j hj
    rw [Std.Array.repeat_val, List.getElem?_replicate]
    simpa using hj
  obtain ⟨u, filled, hu⟩ := fill g 256 _ 0#usize (by rfl) init
  have load : (if g then posix_byte_kind.GNU_BYTES else posix_byte_kind.POSIX_BYTES) = ok u := by
    cases g <;> simpa [posix_byte_kind.GNU_BYTES, posix_byte_kind.POSIX_BYTES, classify] using filled
  have h : b.val < 256 := b.hBounds
  have fetch := hu b.val h
  rw [ite_eq_left h] at fetch
  simp only [posix_byte_kind, load, bind_ok, lift, Std.Array.index_usize]
  simp [fetch]

end CliResponse.Extracted
