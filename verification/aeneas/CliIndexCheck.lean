import CliTrieEdge

/-! A slot certificate has an expected base and match flags and the
byte string for that prefix. A leading one distinguishes the root
from a vacant slot and preserves all leading zero bytes. -/
open Aeneas Aeneas.Std CliTrie
namespace CliIndex

abbrev Names := Nat → Nat
abbrev Flags := Std.U8 × Std.U8 × Std.U8 × Std.U8

def decode (row : Nat) : Node :=
  (UScalar.field .U16 0 row, UScalar.field .U16 16 row,
    UScalar.field .U8 32 row, UScalar.field .U8 40 row,
    UScalar.field .U8 48 row, UScalar.field .U8 56 row)

def key (slot : Names) (i : Nat) := slot i >>> 48
def base (slot : Names) (i : Nat) := slot i % 65536
def flags (slot : Names) (i : Nat) : Flags :=
  let data := slot i % (2^48)
  (UScalar.field .U8 16 data, UScalar.field .U8 24 data,
   UScalar.field .U8 32 data, UScalar.field .U8 40 data)

def cell (slot : Nat → Nat) (len i n : Nat) : Bool :=
  let parent := n % 65536
  let key := slot i >>> 48
  n < 2^64 && slot i % (2^48) == n >>> 16 &&
  (if i == 0 then parent == 65535 && key == 1
   else if parent == 0 then key == 0
   else
    let p := parent - 1
    let base := slot p % 65536
    let before := slot p >>> 48
    p < len && before > 0 && base ≤ i && i < base + 256 &&
      key == before * 256 + (i - base))

def verify (slot : Nat → Nat) (len : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | i, n :: ns => cell slot len i n && verify slot len (i+1) ns

/-- Occupied non-root slots carry a parent pointer. The spelling must
be that parent's spelling followed by the edge byte. -/
structure Correct (slot : Names) (len i : Nat) (node : Node) : Prop where
  offset : node.2.1.val = base slot i
  data : node.2.2 = flags slot i
  shape : (i = 0 ∧ node.1.val = 65535 ∧ key slot i = 1) ∨
    (i ≠ 0 ∧ ((node.1.val = 0 ∧ key slot i = 0) ∨
      ∃ p, node.1.val = p + 1 ∧ p < len ∧ 0 < key slot p ∧
        base slot p ≤ i ∧ i < base slot p + 256 ∧
        key slot i = key slot p * 256 + (i - base slot p)))

structure Valid (slot : Names) (ns : List Node) : Prop where
  size : ns.length < 65535
  rows : ∀ i n, ns[i]? = some n → Correct slot ns.length i n

private theorem fields (slot : Names) (i n : Nat)
    (h : slot i % 2^48 = n >>> 16) :
    (decode n).2.1.val = base slot i ∧ (decode n).2.2 = flags slot i := by
  constructor
  · change (BitVec.ofNat 16 (n >>> 16)).toNat = slot i % 65536
    rw [BitVec.toNat_ofNat, ← h, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 16 ∣ 2 ^ 48)]
    rfl
  · simp only [decode, flags, h, UScalar.field, ← Nat.shiftRight_add]

theorem checked (slot : Names) (len i n : Nat) (hit : cell slot len i n = true) :
    Correct slot len i (decode n) := by
  have parent : (decode n).1.val = n % 65536 := by
    change (BitVec.ofNat 16 (n >>> 0)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.shiftRight_zero]
  simp only [cell, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hit
  obtain ⟨⟨_,data⟩,step⟩ := hit
  obtain ⟨off, eq⟩ := fields slot i n data
  refine ⟨off,eq,?_⟩
  simp only [parent, key, base]
  split at step
  · exact .inl ⟨by assumption, by simpa using step⟩
  · refine .inr ⟨by assumption,?_⟩
    split at step
    · exact .inl ⟨by assumption, by simpa using step⟩
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at step
      obtain ⟨⟨⟨⟨bound,pos⟩,lo⟩,hi⟩,eq⟩ := step
      exact .inr ⟨n % 65536 - 1, by omega, bound, pos, lo, hi, eq⟩

private theorem allRows (slot : Names) (len pos : Nat) (raw : List Nat)
    (h : verify slot len pos raw = true) :
    ∀ i n, (raw.map decode)[i]? = some n → Correct slot len (pos + i) n := by
  induction raw generalizing pos with
  | nil => simp
  | cons row rest ih =>
    simp only [verify, Bool.and_eq_true] at h
    rintro (_|i) n hit
    · simp only [List.map_cons,List.getElem?_cons_zero,Option.some.injEq] at hit
      subst n
      exact checked slot len pos row h.1
    · rw [show pos + (i+1) = (pos+1) + i by omega]
      exact ih (pos+1) h.2 i n (by simpa using hit)

theorem certified (slot : Names) (ns : List Node) (raw : List Nat) (len : Nat)
    (table : ns = raw.map decode) (size : raw.length = len) (short : len < 65535)
    (h : verify slot len 0 raw = true) : Valid slot ns := by
  rw [table]
  constructor
  · simpa [size] using short
  · simpa only [List.length_map, size, Nat.zero_add] using allRows slot len 0 raw h

end CliIndex
