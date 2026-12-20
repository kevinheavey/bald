import HistoryTail

/-! The active prefix is checked by the caller. For each byte the
reference history consults only that prefix, a verified reset, or
the preceding frame. It never reads a retired byte as an origin. -/
open Aeneas Aeneas.Std Result history
namespace Evidence

structure Frame where
  active : Std.U64
  live : List Std.U8
  spare : Octets
  extent : live.length = active.val

def Frame.bytes (x : Frame) := x.live ++ x.spare.val

def Frame.reset (x : Frame) : Prop :=
  x.active.val > 0 ∧ 2 * x.active.val + 65536 = x.bytes.length ∧ Zero x.spare.val

theorem Frame.fresh (x : Frame) :
    x.reset ↔ Fresh x.active.val x.spare.val.length ∧ Zero x.spare.val := by
  simp only [reset, bytes, List.length_append, x.extent, Fresh]
  rw [← and_assoc]
  exact and_congr (by omega) Iff.rfl

/-- A predecessor is optional. If supplied, it is the same slot, at
the *current* boundary, even when the table grew or shrank. -/
def Prior (x : Frame) (xs : List Frame) : Option Octets → Prop
  | none => True
  | some t => ∃ y ys, xs = y :: ys ∧ y.bytes.length = x.bytes.length ∧
      t.val = y.bytes.drop x.active.val

def Verified : List Frame → Prop
  | [] => True
  | x :: xs => Verified xs ∧ ∃ old, Prior x xs old ∧
      relr.checked_tail x.active x.spare old = ok true

open Classical in
noncomputable def origin (i : Nat) : List Frame → Option Std.U8
  | [] => none
  | x :: xs =>
    if i < x.active.val then x.live[i]?
    else if x.reset then some 0#u8
    else origin i xs

theorem admitted (x : Frame) (xs : List Frame) (h : Verified (x :: xs)) :
    x.reset ∨ ∃ y ys, xs = y :: ys ∧ y.bytes.length = x.bytes.length ∧
      x.spare.val = y.bytes.drop x.active.val := by
  obtain ⟨_,old,prior,ok⟩ := h
  have check := checked x.active x.spare old
  rw [ok, WP.spec_ok] at check
  rcases check.mp rfl with eq | reset
  · right
    cases old with
    | none => contradiction
    | some previous =>
      obtain ⟨y,ys,rfl,extent,offset⟩ := prior
      exact ⟨y,ys,rfl,extent,(Option.some.inj eq).symm.trans offset⟩
  · exact .inl (x.fresh.mpr reset)

private theorem suffixByte (x : Frame) (i : Nat) (inactive : x.active.val ≤ i) :
    x.bytes[i]? = x.spare.val[i - x.active.val]? := by
  rw [Frame.bytes,List.getElem?_append_right (by rw [x.extent]; exact inactive),x.extent]

/-- X29 by induction over any finite sequence of successfully checked
images. A new allocation must clear the whole spare region. -/
theorem provenance (i : Nat) (x : Frame) (xs : List Frame)
    (h : Verified (x :: xs)) (mem : i < x.bytes.length) :
    origin i (x :: xs) = x.bytes[i]? := by
  induction xs generalizing x
  all_goals
    rw [origin]
    split
    · rename_i live
      rw [Frame.bytes,List.getElem?_append_left (by rw [x.extent]; exact live)]
    rename_i inactive
    rw [suffixByte x i (by omega)]
    split
    · rename_i reset
      have lt : i - x.active.val < x.spare.val.length := by
        simp only [Frame.bytes, List.length_append, x.extent] at mem
        omega
      rw [List.getElem?_eq_getElem lt, reset.2.2 _ (List.getElem_mem lt)]
    rename_i keep
    obtain ⟨z,zs,eq,len,bytes⟩ := (admitted _ _ h).resolve_left keep
    cases eq
  rename_i y ys ih
  rw [ih y h.1 (by omega),bytes,List.getElem?_drop,Nat.add_sub_of_le (by omega)]

/-- X30 holds for every suffix too short to be a new reserve. One
changed byte invalidates inheritance, even at the very end. -/
theorem smallTail (active : Std.U64) (now : Octets) (old : Option Octets)
    (small : now.val.length ≤ 65536) :
    relr.checked_tail active now old ⦃ b =>
      b ↔ ∃ prior, old = some prior ∧ now.val.length = prior.val.length ∧
        ∀ i : Nat, i < now.val.length → now.val[i]? = prior.val[i]? ⦄ := by
  apply WP.spec_mono (checked _ _ _)
  intro b hb
  have impossible : ¬Fresh active.val now.val.length := by unfold Fresh; omega
  simp only [hb,impossible,false_and,or_false]
  cases old with
  | none => simp
  | some s =>
    simp only [Option.map_some, Option.some.injEq]
    constructor
    · intro h
      exact ⟨s,rfl,by rw [h],by simp [h]⟩
    · rintro ⟨p,rfl,len,all⟩
      apply List.ext_getElem?
      intro i
      by_cases h : i < now.val.length
      · exact (all i h).symm
      · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

#print axioms provenance
#print axioms smallTail
end Evidence
