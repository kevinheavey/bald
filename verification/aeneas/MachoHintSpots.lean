import LeFields
import MachoLinkHintBytes

/-! The instructions of an object's pieces in the bytes of an image. -/
open Aeneas Aeneas.Std
open MachoLink.Meaning (Area)
namespace MachoHintSpots

/-- A piece of an object, and where the file has it. -/
structure Spot where
  area : Area
  file : Nat

/-- The pieces have no address of the object and no byte of the file in common. -/
def Apart (spots : List Spot) : Prop := spots.Pairwise fun s t =>
  (s.area.start+s.area.size ≤ t.area.start ∨ t.area.start+t.area.size ≤ s.area.start) ∧
    (s.file+s.area.size ≤ t.file ∨ t.file+t.area.size ≤ s.file)

/-- The whole instruction at `a` lies in the piece. -/
def Spot.Holds (s : Spot) (a : Nat) : Prop := s.area.start ≤ a ∧ a+4 ≤ s.area.start+s.area.size

instance (s : Spot) (a) : Decidable (s.Holds a) := inferInstanceAs (Decidable (_ ∧ _))

/-- Where the file has the instruction at `a`. -/
def field (spots : List Spot) (a : Nat) : Option Nat :=
  if a%4 = 0 then (spots.find? (·.Holds a)).map fun s => s.file+(a-s.area.start) else none

/-- The instructions of an object by their addresses in it, and zero anywhere else. -/
def words (spots : List Spot) (b : List Std.U8) (a : Nat) : Nat := (field spots a).elim 0 (LeFields.word b)

theorem pick {spots : List Spot} (apart : Apart spots) {s} (mem : s ∈ spots) {t} (mem' : t ∈ spots) (ne : s ≠ t) :
    (s.area.start+s.area.size ≤ t.area.start ∨ t.area.start+t.area.size ≤ s.area.start) ∧
      (s.file+s.area.size ≤ t.file ∨ t.file+t.area.size ≤ s.file) := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mem
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mem'
  have all := List.pairwise_iff_getElem.mp apart
  rcases Nat.lt_trichotomy i j with lt | rfl | lt
  · exact all i j hi hj lt
  · exact absurd rfl ne
  · have := all j i hj hi lt; omega

theorem field_at {spots : List Spot} (apart : Apart spots) {s} (mem : s ∈ spots) {a} (holds : s.Holds a) (whole : a%4 = 0) :
    field spots a = some (s.file+(a-s.area.start)) := by
  rw [field,ite_eq_left whole]
  cases found : spots.find? (·.Holds a) with
  | none => exact absurd (decide_eq_true holds) (List.find?_eq_none.mp found s mem)
  | some t =>
    have there : t.Holds a := by simpa using List.find?_some found
    by_cases e : s = t
    · rw [e]; rfl
    · have := pick apart mem (List.mem_of_find?_eq_some found) e
      unfold Spot.Holds at *; omega

theorem field_some {spots : List Spot} {a k} (h : field spots a = some k) :
    a%4 = 0 ∧ ∃ s ∈ spots, s.Holds a ∧ k = s.file+(a-s.area.start) := by
  unfold field at h
  split_ifs at h with whole
  obtain ⟨s,found,is⟩ := Option.map_eq_some_iff.mp h
  exact ⟨whole,s,List.mem_of_find?_eq_some found,by simpa using List.find?_some found,is.symm⟩

/-- Different instructions have no bytes in common. -/
theorem fields_apart {spots : List Spot} (apart : Apart spots) {a b j k} (ha : field spots a = some j) (hb : field spots b = some k)
    (ne : a ≠ b) : j+4 ≤ k ∨ k+4 ≤ j := by
  obtain ⟨wa,s,ms,hs,rfl⟩ := field_some ha
  obtain ⟨wb,t,mt,ht,rfl⟩ := field_some hb
  unfold Spot.Holds at *
  by_cases e : s = t
  · subst e; omega
  · have := pick apart ms mt e; omega

/-- Storing one instruction changes that one alone. -/
theorem words_set {spots : List Spot} (apart : Apart spots) {a k} (ha : field spots a = some k) (b : List Std.U8) (room : k+4 ≤ b.length)
    (w : Std.U32) : words spots (LeFields.set b k w) = fun x => if x = a then w.val else words spots b x := by
  funext x
  by_cases e : x = a
  · subst e; simp only [words,ha,Option.elim_some,ite_true]; exact LeFields.word_self b k w room
  · simp only [words,e,ite_false]
    cases hx : field spots x with
    | none => rfl
    | some j => exact LeFields.word_other b k j w room (fields_apart apart ha hx (Ne.symm e)).symm

/-- A byte of no instruction. -/
def Free (spots : List Spot) (i : Nat) : Prop := ∀ a k, field spots a = some k → i < k ∨ k+4 ≤ i

#print axioms words_set
end MachoHintSpots
