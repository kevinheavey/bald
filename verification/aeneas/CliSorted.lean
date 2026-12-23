import DriverOptionsTrie
import CliText

/-! Compact name tables. An offset selects the first byte of a name
and the next field is its byte length. A successful search returns the
bit from that row. A miss points to the first lexicographically larger
name, or the end of the table. -/
open Aeneas Aeneas.Std Result CliText
open bald_driver_options_trie core.slice.Slice
namespace CliSorted

attribute [local implicit_reducible] Str
abbrev Row := Std.U16 × Std.U8 × Bool
abbrev codes (xs : List Std.U8) := xs.map UScalar.val

def label (s : Str) (r : Row) : List Std.U8 :=
  ((bytes s).drop r.1.val).take r.2.1.val

def tail (s : Str) (start : Nat) : Str :=
  Slice.from ((bytes s).drop start) (by
    have h := Slice.length_ineq s
    rw [List.length_drop]
    exact (Nat.sub_le _ _).trans h)

def valid (s : Str) (r : Row) : Bool :=
  Str.boundary s r.1.val &&
    Str.boundary (tail s r.1.val) r.2.1.val

def good (s : Str) (rows : Slice Row) : Bool :=
  rows.val.all (valid s) &&
    decide ((rows.val.map fun r => codes (label s r)).IsChain (· < ·))

theorem read (s : Str) (r : Row) (okRow : valid s r) :
    ∃ value, sorted.name s r = ok value ∧ bytes value = label s r := by
  rcases r with ⟨start, len, b⟩
  unfold valid at okRow
  dsimp only at okRow
  obtain ⟨a, z⟩ := Bool.and_eq_true_iff.mp okRow
  have a' : Str.boundary s start.val := a
  have z' : Str.boundary (Slice.drop s (core.convert.num.FromUsizeU16.from start)) len.val := by
    simpa [tail, bytes, Slice.drop] using z
  simp only [sorted.name, core.str.Str.split_at, uncurry, Aeneas.Std.lift, bind_ok,
    core.convert.num.FromUsizeU16.from_val_eq, core.convert.num.FromUsizeU8.from_val_eq,
    a', z', ↓reduceIte]
  refine ⟨_, rfl, ?_⟩
  simp [label, bytes, Slice.drop]

theorem rowOk {s : Str} {rows : Slice Row} (h : good s rows) {r : Row} (mem : r ∈ rows.val) :
    valid s r := (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1) r mem

theorem increasing {s : Str} {rows : Slice Row} (h : good s rows) {i j : Nat}
    (hi : i < rows.val.length) (hj : j < rows.val.length) (lt : i < j) :
    codes (label s rows.val[i]) < codes (label s rows.val[j]) := by
  have ord : (rows.val.map fun r => codes (label s r)).IsChain (· < ·) :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  exact List.pairwise_iff_getElem.mp (List.pairwise_map.mp ord.pairwise) i j hi hj lt

end CliSorted
