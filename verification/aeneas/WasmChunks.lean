import Aeneas

/-! Bytes at addresses. Segments that Bald has not written yet are read as these. -/
open Aeneas Aeneas.Std
namespace WasmSegment

/-- Bytes with the address of the first. -/
abbrev Chunk := Nat × List Std.U8

def Chunk.stop (c : Chunk) : Nat := c.1+c.2.length

def Chunk.byte? (c : Chunk) (a : Nat) : Option Std.U8 := if c.1 ≤ a then c.2[a-c.1]? else none

/-- The byte at an address. It is zero where there is no chunk. -/
def reads (cs : List Chunk) (a : Nat) : Std.U8 := (cs.findSome? (·.byte? a)).getD 0#u8

theorem Chunk.byte_none {c : Chunk} {a : Nat} (h : a < c.1 ∨ c.stop ≤ a) : c.byte? a = none := by
  unfold Chunk.byte?
  unfold Chunk.stop at h
  split
  · exact List.getElem?_eq_none (by omega)
  · rfl

theorem none_below {cs : List Chunk} {n a : Nat} (h : ∀ c ∈ cs, c.stop ≤ n) (le : n ≤ a) : cs.findSome? (·.byte? a) = none :=
  List.findSome?_eq_none_iff.mpr fun c mem => Chunk.byte_none (.inr (Nat.le_trans (h c mem) le))

theorem reads_snoc {cs ds : List Chunk} {c : Chunk} (same_ : ∀ a, reads cs a = reads ds a) (one : ∀ d ∈ cs, d.stop ≤ c.1)
    (two : ∀ d ∈ ds, d.stop ≤ c.1) (a : Nat) : reads (cs ++ [c]) a = reads (ds ++ [c]) a := by
  by_cases le : c.1 ≤ a
  · simp [reads, List.findSome?_append, none_below one le, none_below two le]
  · have none_ : c.byte? a = none := Chunk.byte_none (.inl (by omega))
    simpa [reads, List.findSome?_append, none_] using same_ a

/-- Two chunks with zeros between them are one. -/
theorem reads_joined (cs : List Chunk) {s s' : Nat} {t t' : List Std.U8} (le : s+t.length ≤ s') (a : Nat) :
    reads (cs ++ [(s, t ++ List.replicate (s'-(s+t.length)) 0#u8 ++ t')]) a = reads (cs ++ [(s,t),(s',t')]) a := by
  unfold reads
  rw [List.findSome?_append, List.findSome?_append]
  cases cs.findSome? (·.byte? a) with
  | some => rfl
  | none =>
  simp only [Option.none_or, List.findSome?_cons, List.findSome?_nil, Chunk.byte?]
  by_cases one : s ≤ a
  · simp only [ite_eq_left one]
    by_cases two : a-s < t.length
    · rw [List.append_assoc, List.getElem?_append_left two]
      simp [List.getElem?_eq_getElem two]
    · rw [List.append_assoc, List.getElem?_append_right (by omega), List.getElem?_eq_none (l := t) (by omega)]
      by_cases three : s' ≤ a
      · rw [ite_eq_left three, List.getElem?_append_right (by simp; omega), List.length_replicate,
          show a-s-t.length-(s'-(s+t.length)) = a-s' by omega]
      · rw [ite_eq_right three, List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
        split <;> rename_i eq
        · split at eq <;> cases eq; rfl
        · rfl
  · rw [ite_eq_right one, ite_eq_right one, ite_eq_right (by omega)]

/-- The byte of an input at its address. -/
theorem reads_at {cs : List Chunk} (order : cs.Pairwise fun a b => a.stop ≤ b.1) {c : Chunk} (mem : c ∈ cs) {i : Nat} (lt : i < c.2.length) :
    reads cs (c.1+i) = c.2[i] := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem mem
  have before := fun d hd => (List.pairwise_append.mp order).2.2 d hd c (by simp)
  unfold reads
  rw [List.findSome?_append, none_below before (Nat.le_add_right _ _)]
  simp [Chunk.byte?, lt]

theorem byte_last {ds : List Chunk} {c : Chunk} (order : ∀ d ∈ ds, d.stop ≤ c.1) (a : Nat) :
    reads (ds ++ [c]) a = if c.1 ≤ a ∧ a < c.stop then c.2[a-c.1]?.getD 0#u8 else reads ds a := by
  unfold reads
  rw [List.findSome?_append]
  split
  · next h =>
    rw [none_below order h.1]
    have : a-c.1 < c.2.length := by have := h.2; unfold Chunk.stop at this; omega
    simp [Chunk.byte?, h.1, this]
  · next h =>
    have : c.byte? a = none := Chunk.byte_none (by omega)
    simp [this]

end WasmSegment
