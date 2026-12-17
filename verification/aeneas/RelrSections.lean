import RelrBounds

/-! Section-header admission for the replacement ELF reader. Compose
the extracted field readers and array bounds check following section_records.
The first 64-byte record must exist before reading an extended count. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted
open Reader Replay decode

namespace Sections

def array (s : Bytes) (p n : Nat) : Result Bool := do
  if p + n * 64 < 2^UScalarTy.Usize.numBits then
    let out ← array_end s (scalar p) (scalar n) 64#usize
    ok out.isSome
  else ok false

private theorem fits (s : Bytes) (p n : Nat) :
    array s p n = ok (decide (p + n * 64 ≤ s.val.length)) := by
  unfold array
  split
  · have val (x : Nat) (lt : x < 2^UScalarTy.Usize.numBits) :
        (scalar (ty := .Usize) x).val = x := Nat.mod_eq_of_lt lt
    obtain ⟨r, run, e⟩ := Edit.returned (arrayBounds s (scalar p) (scalar n) 64#usize)
    rw [run, bind_ok]
    simp only [val p (by omega), val n (by omega), show (64#usize).val = 64 by simp] at e
    cases r <;> split at e <;> simp_all
  · have mx : s.val.length < 2^UScalarTy.Usize.numBits := by
      simpa using UScalar.hBounds s.len
    simp [show ¬p + n * 64 ≤ s.val.length by omega]

def check (s : Bytes) (p n : Nat) : Result Bool := do
  if p = 0 then ok true
  else if n = 0 then
    let first ← array s p 1
    if first then
      let size ← u64_at s (scalar (p+32))
      match size with
      | none => ok false
      | some count => array s p count.val
    else ok false
  else array s p n

def extent (s : Bytes) (p n : Nat) : Prop :=
  p = 0 ∨ (if n = 0 then p + 64 ≤ s.val.length ∧
    p + field s (p+32) 8 * 64 ≤ s.val.length else p + n * 64 ≤ s.val.length)

open scoped Classical in
private theorem checkEq (s : Bytes) (p n : Nat) :
    check s p n = ok (decide (extent s p n)) := by
  unfold check
  by_cases z : p = 0
  · simp [z, extent]
  by_cases empty : n = 0
  case neg => simp [z, empty, extent, fits]
  by_cases first : p + 64 ≤ s.val.length
  case neg => simp [z, empty, extent, fits, first]
  have mx : s.val.length < 2^UScalarTy.Usize.numBits := by simpa using UScalar.hBounds s.len
  have pos : (scalar (ty := .Usize) (p+32)).val = p+32 := Nat.mod_eq_of_lt (by omega)
  obtain ⟨a, run, eq⟩ := read64 s (scalar (p+32)) (by rw [pos]; omega)
  simp [z, empty, extent, fits, first, run, eq, pos]

def headers (s : Bytes) : Result Bool := do
  let off ← u64_at s 40#usize
  let num ← u16_at s 60#usize
  match off, num with
  | some p, some n => check s p.val n.val
  | _, _ => ok false

end Sections

theorem sectionBounds (s : Bytes) (header : 64 ≤ s.val.length) :
    Sections.headers s ⦃ b => b = true ↔ Sections.extent s (field s 40 8) (field s 60 2) ⦄ := by
  obtain ⟨p, off, po⟩ := read64 s 40#usize (by simp; omega)
  obtain ⟨n, num, nn⟩ := read16 s 60#usize (by simp; omega)
  simp [Sections.headers, off, num, Sections.checkEq, po, nn]

#print axioms sectionBounds
end Relr.Extracted
