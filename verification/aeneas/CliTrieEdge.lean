import DriverOptionsTrie
import Straight

/-! Packed option tries. The base and candidate byte determine a slot,
but that slot is an edge only if its parent is exactly the current node.
For COFF the byte used to compute the slot is ASCII case folded. -/
open Aeneas Aeneas.Std Result bald_driver_options_trie
namespace CliTrie

abbrev Node := Std.U16 × Std.U16 × Std.U8 × Std.U8 × Std.U8 × Std.U8

def symbol (coff : Bool) (b : Std.U8) : Std.U8 :=
  if coff then ⟨if 65#8 ≤ b.bv ∧ b.bv ≤ 90#8 then b.bv + 32#8 else b.bv⟩ else b

def edge (ns : List Node) (coff : Bool) (atSlot : Nat) (node : Node) (b : Std.U8) :
    Option (Nat × Node) :=
  let dst := node.2.1.val + (symbol coff b).val
  match ns[dst]? with
  | some child => if child.1.val = atSlot + 1 then some (dst, child) else none
  | none => none

theorem valid {ns : List Node} {coff : Bool} {i : Nat} {n : Node} {b : Std.U8} {j : Nat} {c : Node}
    (hit : edge ns coff i n b = some (j, c)) :
    j < ns.length ∧ ns[j]? = some c ∧ c.1.val = i + 1 := by
  simp only [edge] at hit
  split at hit
  · rename_i child found
    split at hit
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hit)
      exact ⟨(List.getElem?_eq_some_iff.mp found).choose, found, by assumption⟩
    · contradiction
  · contradiction

theorem returned {α : Type} {m : Result α} {P : α → Prop} (h : WP.spec m P) :
    ∃ r, m = ok r ∧ P r := by
  cases m <;> simp_all

theorem lower (coff : Bool) (b : Std.U8) :
    (if coff then core.num.U8.to_ascii_lowercase b else ok b) = ok (symbol coff b) := by
  cases coff
  · rfl
  · obtain ⟨x, result, eq⟩ := returned (core.num.U8.to_ascii_lowercase.spec b)
    cases x
    simp [result, symbol, ← eq]

def project (pair : Std.Usize × Node) : Nat × Node := (pair.1.val, pair.2)

set_option linter.unusedSimpArgs false in
theorem step (ns : Slice Node) (coff : Bool) (i : Std.Usize) (n : Node) (b : Std.U8)
    (inside : i.val < ns.val.length) :
    ∃ out, transition ns i n b coff = ok out ∧ out.map project = edge ns.val coff i.val n b := by
  rcases n with ⟨parent, base, exactMask, joined, equals, count⟩
  -- The checked and wrapping additions have the same results.
  obtain ⟨dst, add, wrapped, index⟩ := Straight.plusSize (core.convert.num.FromUsizeU16.from base)
    (core.convert.num.FromUsizeU8.from (symbol coff b)) (by scalar_tac)
  simp only [core.convert.num.FromUsizeU16.from_val_eq, core.convert.num.FromUsizeU8.from_val_eq] at index
  obtain ⟨tag, succ, wrappedTag, tagVal⟩ := Straight.plusSize i 1#usize (by scalar_tac)
  change tag.val = i.val + 1 at tagVal
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice _) ns dst = ok ns.val[dst.val]? := by
    simp [core.slice.Slice.get]
  simp [transition, lower, Aeneas.Std.lift, edge, ← index, add, wrapped, get]
  cases ns.val[dst.val]? with
  | none => exact ⟨none, by simp, rfl⟩
  | some child =>
    rcases child with ⟨p, next, x, y, z, a⟩
    have eq : core.convert.num.FromUsizeU16.from p = tag ↔ p.val = i.val + 1 := by
      constructor
      · intro h
        simpa [tagVal] using congrArg UScalar.val h
      · intro h
        apply UScalar.eq_of_val_eq
        simp [tagVal, h]
    simp [succ, wrappedTag, eq, project]

end CliTrie
