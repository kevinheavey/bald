import DynProbe

/-! The direct table uses a separate bitmap. Ignore the initial payload
of each cell until a write publishes it. Each occupancy update follows its
write, with exclusive access to both arrays. Addresses here are slot
indices. Allocation, bounds, provenance and lifetimes are external. -/
namespace Relr.Dynamic.Shard.Bits
open Pool

structure Storage where
  cells : Nat → Option Entry
  words : Nat → Nat

def blank : Storage := ⟨fun _ => none,fun _ => 0⟩
def bit (i : Nat) := 1 <<< (i%64)
def live (s : Storage) (i : Nat) := (s.words (i/64) &&& bit i) != 0

theorem mask (w i : Nat) :
    (w &&& bit i != 0) = w.testBit (i%64) := by
  have zero : w &&& bit i = 0 ↔ w.testBit (i%64) = false := by
    constructor
    · intro h
      have v := congrArg (fun n : Nat => n.testBit (i%64)) h
      simpa [bit,Nat.shiftLeft_eq,Nat.testBit_and,Nat.testBit_two_pow] using v
    · intro h
      apply Nat.eq_of_testBit_eq
      intro j
      by_cases eq : i%64 = j
      · subst j
        simp [Nat.testBit_and,h]
      · simp [bit,Nat.shiftLeft_eq,Nat.testBit_and,Nat.testBit_two_pow,eq]
  cases e : w.testBit (i%64) <;> simp [zero,e]

def publish (s : Storage) (i : Nat) (r : Entry) : Storage :=
  let cells := fun k => if k = i then some r else s.cells k
  ⟨cells,fun k => if k = i/64 then s.words k ||| bit i else s.words k⟩

theorem wordBound {w : Nat} (bound : w < 2^64) (i : Nat) :
    w ||| bit i < 2^64 := by
  apply Nat.or_lt_two_pow bound
  simp only [bit,Nat.shiftLeft_eq,Nat.one_mul]
  exact Nat.pow_lt_pow_of_lt (by decide) (Nat.mod_lt i (by decide))

theorem publication (s : Storage) (i j : Nat) (r : Entry) :
    live (publish s i r) j = if j = i then true else live s j := by
  simp only [live,mask,publish]
  by_cases w : j/64 = i/64
  · rw [if_pos w,Nat.testBit_or]
    by_cases eq : j = i
    · subst j
      simp [bit,Nat.shiftLeft_eq,Nat.testBit_two_pow]
    · have diff : i%64 ≠ j%64 := by omega
      simp [bit,Nat.shiftLeft_eq,Nat.testBit_two_pow,eq,diff]
  · simp [w,show j ≠ i by omega]

def Valid (s : Storage) :=
  (∀ k, s.words k < 2^64) ∧ ∀ i, live s i = (s.cells i).isSome

theorem empty : Valid blank := by
  simp [Valid,live,blank]

theorem write {s : Storage} (ok : Valid s) (i : Nat) (r : Entry) :
    Valid (publish s i r) := by
  constructor
  · intro k
    simp only [publish]
    split
    · exact wordBound (ok.1 k) i
    · exact ok.1 k
  · intro j
    rw [publication]
    by_cases eq : j = i <;> simp [eq,publish,ok.2]

theorem readable {s : Storage} (ok : Valid s) {i : Nat} (hit : live s i) :
    ∃ r, s.cells i = some r := by
  rw [ok.2] at hit
  cases e : s.cells i <;> simp_all

/-- Viewing each slot through the occupancy mask gives precisely the
optional entries used by Probe.Table, including for untouched cells. -/
def observe (s : Storage) (i : Nat) :=
  if live s i then s.cells i else none

theorem observation {s : Storage} (ok : Valid s) (i : Nat) :
    observe s i = s.cells i := by
  rw [observe,ok.2]
  cases s.cells i <;> rfl

theorem replace {s : Storage} (ok : Valid s) (i j : Nat) (r : Entry) :
    observe (publish s i r) j = if j = i then some r else observe s j := by
  rw [observation (write ok i r),observation ok]
  rfl

def build (ops : List (Nat × Entry)) :=
  ops.foldl (fun s p => publish s p.1 p.2) blank

theorem constructed (ops : List (Nat × Entry)) : Valid (build ops) := by
  have go (xs : List (Nat × Entry)) (s : Storage) (ok : Valid s) :
      Valid (xs.foldl (fun t p => publish t p.1 p.2) s) := by
    induction xs generalizing s with
    | nil => exact ok
    | cons p _ ih => exact ih _ (write ok p.1 p.2)
  exact go ops blank empty

/-- A rehash can visit occupied indices in any order. Each source read
has a value and the destination again satisfies the invariant. -/
theorem growth {s : Storage} (ok : Valid s) (moves : List (Nat × Nat))
    (onlyLive : ∀ p ∈ moves, live s p.1) :
    ∃ ops, ops.map (fun q => (some q.2, q.1)) = moves.map (fun p => (s.cells p.1, p.2)) ∧
      Valid (build ops) := by
  induction moves with
  | nil => exact ⟨[],rfl,empty⟩
  | cons p ps ih =>
    obtain ⟨r,h⟩ := readable ok (onlyLive p (by simp))
    obtain ⟨ops,rel,_⟩ := ih (fun q hq => onlyLive q (by simp [hq]))
    exact ⟨(p.2,r)::ops,by simp [h,rel],constructed _⟩

end Relr.Dynamic.Shard.Bits
