import Std

/-! The arithmetic part of DriverExtentCaller.placed, before any placement or
layout transport. Use DriverSymbolMetadata.chunks for ls, the decoded records
for gs and (DriverSymbolMetadata.globals workers g).chunks for parts. The
partition and prefix facts are DriverSymbolMetadata.back and bounded.

The map/sum expressions below are the operands of DriverHeaderTail.requestFrom
with name s := s.2.val. No tiny dispatch or particular partition is needed.
This file does not establish the execution of the parallel join. -/
namespace DriverExtentSymbols

variable {α β : Type} (name : α → List β)

/-- The two reductions in bald-output-build use the same byte measure. -/
def bytes (xs : List α) := (xs.map fun s => (name s).length + 1).sum

/-- An independent description of the bytes reserved by the writer.
An empty name consumes its own terminator even next to another empty name. -/
def payload (nul : β) (xs : List α) := xs.flatMap fun s => name s ++ [nul]

theorem payloadLength (nul : β) (xs : List α) :
    (payload name nul xs).length = bytes name xs := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    simp only [payload, List.flatMap_cons, List.length_append, List.length_singleton,
      bytes, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]

theorem reduce (cs : List (List α)) :
    (cs.map (bytes name)).sum = bytes name cs.flatten := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons, List.sum_cons, ih, List.flatten_cons]
    simp [bytes]

/-- A per-record bound also protects intermediate sums when stripped.
It applies equally to a single name, a worker chunk and the whole input. -/
theorem partialSum {xs ys : List α} {width : Nat}
    (sub : ys.Sublist xs) (fits : ∀ s ∈ xs, (name s).length < width) :
    bytes name ys ≤ xs.length * width := by
  apply Nat.le_trans _ (Nat.mul_le_mul_right width sub.length_le)
  have h : ∀ s ∈ ys, (name s).length < width := fun s m => fits s (sub.subset m)
  clear sub fits
  induction ys with
  | nil => simp [bytes]
  | cons s ys ih =>
    have := h s (by simp)
    specialize ih fun x m => h x (by simp [m])
    simp only [bytes, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at *
    omega

variable (ls : List (List α)) (gs : List α) (parts : List (List α))

/-- Both the reserved null symbol and the initial NUL are separate from
the records returned by the gatherer. Global records with local binding
affect first_global but contribute just once to each table. -/
theorem tables (nul : β) (strip : Bool) (partition : parts.flatten = gs) :
    let all := ls.flatten ++ gs
    let count := (ls.map List.length).sum
    let names := (ls.map (bytes name)).sum + (parts.map (bytes name)).sum
    (if strip then 0 else 1 + count + gs.length) * 24 =
      (if strip then 0 else (1 + all.length) * 24) ∧
    (if strip then 0 else 1 + names) =
      (if strip then [] else nul :: payload name nul all).length := by
  cases strip
  · simp only [Bool.false_eq_true, ite_false, ← List.length_flatten, List.length_append,
      Nat.add_assoc, List.length_cons, payloadLength, reduce, partition]
    simp [bytes, Nat.add_comm]
  · simp

/-- The name-byte premise in DriverHeaderTail.Source.gather. For a tiny
job take width = 2^26. For larger jobs the cap can trade record count
against maximum name length without a bound on either reduction. -/
theorem gather {width : Nat} (partition : parts.flatten = gs)
    (short : ∀ s ∈ ls.flatten ++ gs, (name s).length < width)
    (capacity : (ls.flatten ++ gs).length * width ≤ 2^30) :
    (ls.map (bytes name)).sum + (parts.map (bytes name)).sum ≤ 2^30 := by
  have total := Nat.le_trans (partialSum name (List.Sublist.refl _) short) capacity
  rw [reduce, reduce, partition]
  simpa only [bytes, List.map_append, List.sum_append] using total

/-- Arithmetic fields small, machine and index of Request.Limits on
x86-64. The section count, section name room and data end are independent
of the symbol job. For these fields alone the pointwise bound suffices
even for large jobs. No product test or aggregate name budget is needed. -/
theorem limits (strip : Bool) (hidden data room rows : Nat)
    (partition : parts.flatten = gs) (prefixBound : hidden ≤ gs.length)
    (count : (ls.flatten ++ gs).length ≤ 2^24)
    (short : ∀ s ∈ ls.flatten ++ gs, (name s).length < 2^26)
    (dataBound : data ≤ 2^61) (few : rows < 2^31) (sections : room + 48 < 2^32) :
    let locals := (ls.map List.length).sum
    let globals := parts.flatten.length
    let names := (ls.map (bytes name)).sum + (parts.map (bytes name)).sum
    let symbols := if strip then 0 else 1 + locals + globals
    let strings := if strip then 0 else 1 + names
    let first := if strip then 0 else 1 + locals + hidden
    let start := (data + (8-1)) / 8 * 8
    let last := start + symbols * 24 + strings
    locals + globals ≤ 2^24 ∧ hidden ≤ globals ∧ names ≤ 2^50 ∧
    last + 4 * symbols < 2^62 ∧
    last + 4 * symbols + 12 + (room + 48) + 64 * (rows + 5) ≤ 2^64 - 1 ∧
    first < 2^32 := by
  have total : bytes name (ls.flatten ++ gs) ≤ 2^50 :=
    Nat.le_trans (partialSum name (List.Sublist.refl _) short)
      (Nat.mul_le_mul_right (2^26) count)
  have names : (ls.map (bytes name)).sum + (parts.map (bytes name)).sum ≤ 2^50 := by
    rw [reduce, reduce, partition]
    simpa only [bytes, List.map_append, List.sum_append] using total
  rw [List.length_append] at count
  simp only [← List.length_flatten, partition]
  refine ⟨count, prefixBound, names, ?_⟩
  cases strip <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega

#print axioms payloadLength
#print axioms reduce
#print axioms partialSum
#print axioms tables
#print axioms gather
#print axioms limits

section
-- Empty chunks contribute no bytes. Empty names and repeated byte
-- sequences each get their own terminator, even after an embedded zero.
private def sample : List (List (List Nat)) := [[], [[], [65,0]], [[65,0]]]
#guard sample.map (bytes id) == [0,4,3]
#guard 0 :: payload id 0 sample.flatten == [0,0,65,0,0,65,0,0]
#guard 0 :: payload id 0 ([] : List (List Nat)) == [0]
end
end DriverExtentSymbols
