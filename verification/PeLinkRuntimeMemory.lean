import PeLinkView
import Std.Data.HashSet

/-! The memory of a PE image, before and after the loader moves it.
The runtime tables are read from here, by address, as the operating
system reads them. Addresses are relative to the image base. -/
namespace PeLink
open CoreLink

/-- Run a check on every element. -/
def each (xs : List α) (f : α → Result Unit) : Result Unit :=
  match xs with
  | [] => .ok ()
  | x::xs => do f x; each xs f

theorem each_ok {xs : List α} {f : α → Result Unit} (h : each xs f = .ok ()) : ∀ x ∈ xs, f x = .ok () := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨_,hx,hs⟩ := bind_ok.mp h
    simp only [List.mem_cons,forall_eq_or_imp]
    exact ⟨hx,ih hs⟩

/-- Named tests, which must all hold. -/
def audit (tests : List (Bool × String)) : Result Unit := each tests fun t => require t.1 t.2

theorem audit_ok {tests : List (Bool × String)} (h : audit tests = .ok ()) : ∀ t ∈ tests, t.1 = true :=
  fun t mem => require_ok.mp (each_ok h t mem)

structure Memory where
  bytes : ByteArray
  machine : Machine
  base : Nat
  size : Nat
  /-- The headers and the sections, which do not overlap. -/
  regions : Array Region
  /-- As in `View`. -/
  directories : Array (Nat × Nat)
  /-- Whether the loader may choose another base. -/
  movable : Bool
  /-- The pointers that it then adjusts. -/
  rebased : Std.HashSet Nat

namespace Memory
variable (m : Memory)

/-- The size of a pointer. -/
def width : Nat := if m.machine = .i386 then 4 else 8

/-- The region that holds all `n` bytes at an address. -/
def region? (a n : Nat) : Option Region :=
  m.regions.find? fun r => r.address ≤ a && a+n ≤ r.address+r.size

/-- Memory that the file does not fill is zero. -/
def byte (a : Nat) : Option Nat := (m.region? a 1).map fun r =>
  if a-r.address < r.stored then (m.bytes.get! (r.offset+(a-r.address))).toNat else 0

/-- A little-endian number of `n` bytes. -/
def number? (a : Nat) : Nat → Option Nat
  | 0 => some 0
  | n+1 => do
    let low ← m.byte a
    let high ← number? (a+1) n
    return low+256*high

def number (a n : Nat) : Result Nat :=
  match m.number? a n with
  | some v => .ok v
  | none => .error s!"unmapped field at {a}"

def mapped (a n : Nat) : Bool := (m.region? a n).any (·.read)
def writable (a n : Nat) : Bool := (m.region? a n).any fun r => r.read && r.write
/-- Whether all `n` bytes at an address can run. -/
def runs (a n : Nat) : Bool := (m.region? a n).any (·.execute)

/-- The address and size of a table that a directory names. -/
def directory (i : Nat) : Option (Nat × Nat) := do
  let d ← m.directories[i]?
  if d.1 = 0 then none else some d

/-- Read a pointer. The result is the address relative to the image, or
nothing for a null pointer. The loader must adjust exactly the others. -/
def pointer (a : Nat) : Result (Option Nat) := do
  let v ← m.number a m.width
  if v = 0 then
    require (!m.rebased.contains a) s!"rebased null pointer at {a}"
    return none
  require (m.base ≤ v && v ≤ m.base+m.size) s!"pointer at {a} is outside the image"
  require (!m.movable || m.rebased.contains a) s!"pointer at {a} has no base relocation"
  return some (v-m.base)

/-- The bases that the loader can choose. -/
def Allowed (at_ : Nat) : Prop :=
  (at_ = m.base ∨ m.movable = true) ∧ 0 < at_ ∧ at_+m.size < 2^(8*m.width)

/-- A pointer-sized word once the image is at a base. The loader adds the
distance it moved to each field that has a base relocation. -/
def loaded (at_ a : Nat) : Option Nat := (m.number? a m.width).map fun (v : Nat) =>
  if m.rebased.contains a then (((v : Int)+at_-m.base) % 2^(8*m.width)).toNat else v

variable {m}

theorem number_ok {a n v : Nat} : m.number a n = .ok v ↔ m.number? a n = some v := by
  unfold number; split <;> simp_all

theorem pointer_some {a r : Nat} (h : m.pointer a = .ok (some r)) {at_ : Nat} (ok : m.Allowed at_) :
    m.loaded at_ a = some (at_+r) := by
  obtain ⟨v,hv,h⟩ := bind_ok.mp h
  split at h
  · obtain ⟨_,_,h⟩ := bind_ok.mp h
    cases h
  · obtain ⟨_,range,h⟩ := bind_ok.mp h
    obtain ⟨_,moves,h⟩ := bind_ok.mp h
    simp only [require_ok,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,Bool.not_eq_true'] at range moves
    injection h with h
    injection h with h
    obtain ⟨base,_,top⟩ := ok
    rw [loaded,number_ok.mp hv,Option.map_some]
    have fits : ((v : Int)+at_-m.base) % 2^(8*m.width) = (v : Int)+at_-m.base := by
      refine Int.emod_eq_of_lt (by omega) ?_
      have : ((at_+m.size : Nat) : Int) < ((2^(8*m.width) : Nat) : Int) := Int.ofNat_lt.mpr top
      push_cast at this
      omega
    split
    · rw [fits]; congr 1; omega
    · rename_i fixed
      have : at_ = m.base := base.resolve_right fun mv => by simp_all
      congr 1; omega

theorem pointer_none {a : Nat} (h : m.pointer a = .ok none) (at_ : Nat) : m.loaded at_ a = some 0 := by
  obtain ⟨v,hv,h⟩ := bind_ok.mp h
  split at h
  · rename_i zero
    obtain ⟨_,fixed,_⟩ := bind_ok.mp h
    simp only [require_ok,Bool.not_eq_true'] at fixed
    simp [loaded,number_ok.mp hv,zero,fixed]
  · obtain ⟨_,_,h⟩ := bind_ok.mp h
    obtain ⟨_,_,h⟩ := bind_ok.mp h
    cases h

end Memory
end PeLink
