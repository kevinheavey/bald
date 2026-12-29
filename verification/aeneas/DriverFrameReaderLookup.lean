import DriverFrameChoiceLoop

/-! Reader projection for an ELF64 header borrowed from the sections slice.
The base is the address of that slice, including after alignment repair.
The SIMD nul_len contract is a bounded first-zero scan. -/
namespace DriverFrameReader
open DriverFrameChoice

def displacement (base addr : Nat) := (addr + 2^64 - base) % 2^64

def slot (base addr : Nat) (cache : List Nat) : Option Nat :=
  let off := displacement base addr
  if off % 64 = 0 then cache[off / 64]? else none

theorem borrowed (base i : Nat) (room : base + 64*i < 2^64) (cache : List Nat) :
    slot base (base + 64*i) cache = cache[i]? := by
  have eq : displacement base (base + 64*i) = 64*i := by
    unfold displacement
    rw [show base + 64*i + 2^64 - base = 64*i + 2^64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  simp [slot,eq]

/-- A missing entry takes the outer fallback. Zero encodes a lazy length.
The two remaining guards are checked_add and the end of shstrtab. -/
def lookup (start size : Nat) (entry : Option Nat) (readBytes : Nat → Bytes)
    (cold : Bytes) : Bytes :=
  match entry with
  | none => cold
  | some 0 => cold
  | some (n+1) =>
    if start + n < 2^64 && start + n ≤ size then readBytes n else cold

/-- A partial cache can end anywhere. Only the numeric length of an
eager entry matters, never its spelling or the choice of eager rows. -/
def Measured (cache : List Nat) (i length : Nat) : Prop :=
  ∀ v, cache[i]? = some v → v = 0 ∨ v = length+1

theorem lookup_eq {cache : List Nat} {base i start size : Nat}
    {readBytes : Nat → Bytes} {cold : Bytes}
    (room : base + 64*i < 2^64) (measured : Measured cache i cold.length)
    (slice : readBytes cold.length = cold) :
    lookup start size (slot base (base + 64*i) cache) readBytes cold = cold := by
  rw [borrowed base i room]
  cases h : cache[i]? with
  | none => rfl
  | some v =>
    rcases measured v h with rfl | rfl
    · rfl
    · simp [lookup,slice]

#print axioms borrowed
#print axioms lookup_eq
end DriverFrameReader
