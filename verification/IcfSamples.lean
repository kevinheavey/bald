/-! The two-bit table in `bald-icf-prefilter::Samples`.

Model one word in modification order. Each `fetch_or` reads its predecessor.
The initial load may miss a set bit and take the slow path at any time.
The workers join before the deferred entries read the word. -/
namespace IcfSamples

abbrev Word := BitVec 64
abbrev Slot := Fin 32

def mark (w : Word) (i : Slot) (b : Fin 2) := w ||| ((1#64 <<< (2 * i.val)) <<< b.val)
def bit (w : Word) (i : Slot) (b : Fin 2) := w.getLsbD (2 * i.val + b.val) = true

theorem bit_mark (w : Word) (i j : Slot) (a b : Fin 2) :
    bit (mark w j b) i a ↔ bit w i a ∨ (i = j ∧ a = b) := by
  simp [bit, mark, ← BitVec.shiftLeft_add, Fin.ext_iff]
  exact or_congr Iff.rfl (by omega)

/-- Record each visit on a fast hit or at its first `fetch_or`. A worker
that finds bit 0 set owes a write to bit 1. The second list tracks these
outstanding writes, which can finish in any order. -/
inductive Run : Word → List Slot → List Slot → Prop where
  | start : Run 0 [] []
  | hot {w xs todo i} : Run w xs todo → bit w i 1 → Run w (i :: xs) todo
  | defer {w xs todo i} : Run w xs todo → ¬ bit w i 0 → Run (mark w i 0) (i :: xs) todo
  | again {w xs todo i} : Run w xs todo → bit w i 0 → Run (mark w i 0) (i :: xs) (i :: todo)
  | finish {w xs left right i} : Run w xs (left ++ i :: right) →
      Run (mark w i 1) xs (left ++ right)

variable {w : Word} {xs todo : List Slot}

/-- As soon as a slot has two visitors, either bit 1 is visible in the
word or a worker still has to set it. No other slot can set this bit. -/
theorem Run.bits (run : Run w xs todo) (i : Slot) :
    (bit w i 0 ↔ 1 ≤ xs.count i) ∧
    (bit w i 1 ∨ i ∈ todo ↔ 2 ≤ xs.count i) := by
  induction run with
  | start => simp [bit]
  | hot | defer | again | finish =>
    simp only [bit_mark, List.mem_append, List.mem_cons, List.count_cons, beq_iff_eq] at *
    grind

theorem Run.joined (run : Run w xs []) (i : Slot) : bit w i 1 ↔ 2 ≤ xs.count i := by
  simpa using (run.bits i).2

/-- A deferred visitor can skip the full fingerprint only if it is
alone in its slot. Two equal layouts always use the same word and slot. -/
theorem Run.unique (run : Run w xs []) (visit : i ∈ xs) (miss : ¬ bit w i 1) : xs.count i = 1 := by
  have positive := List.count_pos_iff.mpr visit
  have below := mt (run.joined i).mpr miss
  omega

end IcfSamples
