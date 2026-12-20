import RelrRowOrder

/-! X132. The same encoded table is eligible for either staged addend.
Keep the read status of the selected image for the next attempt. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.Edit
open decode History

theorem capacity (a : Area) (used : Std.U64) :
    a.with_used used = ok (if used.val ≤ a.capacity.val then some { a with used } else none) := by
  simp [Area.with_used, core.bool.Bool.then_some]

structure Site where
  live : Bool
  value : Nat
  unreadable : Bool

def loadSite (bias : Nat) (s : Site) :=
  if s.live then (s.value + bias) % modulus 8 else s.value

def select (old candidate : Site) (mapped : Bool) (room : Option Area) :=
  if !old.unreadable && mapped && room.isSome then candidate else old

private theorem cancelBias (x y b : Nat) (hx : x < modulus 8) (hy : y < modulus 8)
    (diff : x ≠ y) :
    let left := (x + b) % modulus 8
    let right := (y + b) % modulus 8
    left ≠ right ∧ (modulus 8 - right + left) % modulus 8 = (modulus 8 - y + x) % modulus 8 := by
  refine ⟨fun eq => diff ((Nat.ModEq.add_right_cancel (Nat.ModEq.refl b)
    (show Nat.ModEq (modulus 8) (x + b) (y + b) from eq)).eq_of_lt_of_lt hx hy), ?_⟩
  let a := BitVec.ofNat 64 x
  let c := BitVec.ofNat 64 y
  let bias := BitVec.ofNat 64 b
  have sub : (a + bias) - (c + bias) = a - c := by
    simp [BitVec.sub_eq_add_neg]
  have val := congrArg BitVec.toNat sub
  simp only [BitVec.toNat_sub, BitVec.toNat_add, a, c, bias, BitVec.toNat_ofNat,
    Nat.add_mod_mod, Nat.mod_eq_of_lt (show x < 2^64 from hx),
    Nat.mod_eq_of_lt (show y < 2^64 from hy)] at val
  simpa only [Nat.add_mod_mod, show modulus 8 = 2^64 from rfl] using val

/-- One byte short, an unreadable old image or an unmapped eligible row
rolls back the whole observation. A newly rejected read affects only the
next edit. Addition of the bias cancels even when just one sum wraps. -/
theorem exposed (a : Area) (used : Std.U64) (old : Site) (mapped live bad : Bool)
    (x y bias : Nat) (hx : x < modulus 8) (hy : y < modulus 8) (alive : x ≠ y → live) :
    a.with_used used ⦃ room =>
      let ready := old.unreadable = false ∧ mapped = true ∧ used.val ≤ a.capacity.val
      let l := select old ⟨live,x,bad⟩ mapped room
      let r := select old ⟨live,y,bad⟩ mapped room
      l.live = r.live ∧ l.unreadable = r.unreadable ∧
      (¬ready → l = old ∧ r = old) ∧
      (loadSite bias l ≠ loadSite bias r ↔ x ≠ y ∧ ready) ∧
      (loadSite bias l ≠ loadSite bias r →
        l.live ∧ (modulus 8 - loadSite bias r + loadSite bias l) % modulus 8 =
          (modulus 8 - y + x) % modulus 8) ⦄ := by
  rw [capacity, WP.spec_ok]
  dsimp only
  by_cases ready : old.unreadable = false ∧ mapped = true ∧ used.val ≤ a.capacity.val
  · obtain ⟨ok, mapped, fit⟩ := ready
    by_cases eq : x = y
    · simp [eq, select, ok, mapped, fit]
    · have live := alive eq
      obtain ⟨neq, same⟩ := cancelBias x y bias hx hy eq
      simp [select, ok, mapped, fit, loadSite, live, eq, neq, same]
  · have gate : (!old.unreadable && mapped &&
        (if used.val ≤ a.capacity.val then some { a with used } else none).isSome) = false := by
      split <;> simp_all
    simp [select, gate, ready]

#print axioms exposed
end Relr.Extracted.Edit
