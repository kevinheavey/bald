import DynMerge
import DynPlace

/-! File-local parallel packing followed by ordered output chunk placement.
Stronger alignment later in a local chunk affects its first byte too. -/
namespace Relr.Dynamic.Shard
open Merge

-- Projected from bald-layout-bin-merge-core MIR by dyn_shard.py.
namespace Mir
def shard (n h : Nat) := (h >>> 32) &&& (n-1)
def word (off : Nat) (owned : Bool) := off ||| (if owned then 2^31 else 0)
def hit (same strict : Bool) (off a : Nat) (left right : List Nat) : Bool :=
  (if same then (if strict then (if off &&& (a-1) == 0 then (if left == right then true else false) else false) else (if left == right then true else false)) else false)
end Mir

abbrev Chunk := List Claim

def base (p : Nat) (xs : Chunk) := Place.Mir.up p (alignment xs)

def stop (inc : Bool) (p : Nat) (xs : Chunk) :=
  base p xs + size inc 0 xs

def lift (p : Nat) (s : Slot) : Slot := ⟨s.claim,p+s.start⟩

def chunkSlots (inc : Bool) (p : Nat) (xs : Chunk) :=
  (Merge.pack inc 0 xs).map (lift (base p xs))

def fits (inc : Bool) : Nat → List Chunk → Bool
  | p,[] => p < 2^64
  | p,x::xs =>
    valid inc 0 x && (Merge.pack inc 0 x).all (fun r => r.start < 2^32) &&
      stop inc p x < 2^64 && fits inc (stop inc p x) xs

def place (inc : Bool) : Nat → List Chunk → List Slot
  | _,[] => []
  | p,x::xs => chunkSlots inc p x ++ place inc (stop inc p x) xs

def last (inc : Bool) (p : Nat) (xs : List Chunk) := xs.foldl (stop inc) p

theorem boundary (p : Nat) (x : Chunk) :
    p ≤ base p x ∧ base p x % alignment x = 0 ∧
      ∀ q, p ≤ q → q % alignment x = 0 → base p x ≤ q :=
  Place.aligned p _ (((maximum x _).mp (Nat.le_refl _)).1)

theorem file {inc : Bool} {x : Chunk} (ok : valid inc 0 x) (p : Nat)
    (r : Slot) (hr : r ∈ chunkSlots inc p x) :
    p ≤ r.start ∧ r.start % r.claim.input.align = 0 ∧ r.start+r.claim.len ≤ stop inc p x := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  have h := ((extent ok).2.2 _ hs).2.2
  have b := boundary p x
  refine ⟨Nat.le_trans b.1 (Nat.le_add_right _ _),rebasing ok b.2.1 hs,?_⟩
  simp only [lift,stop,Nat.add_assoc]
  exact Nat.add_le_add_left h _

def ordered (a b : Slot) := a.start+a.claim.len ≤ b.start

theorem file_order {inc : Bool} {x : Chunk} (ok : valid inc 0 x) (p : Nat) :
    (chunkSlots inc p x).Pairwise ordered := by
  apply List.pairwise_map.mpr
  apply (Merge.disjoint ok).imp
  intro a b h
  simp only [ordered,lift,Nat.add_assoc]
  exact Nat.add_le_add_left h _

theorem exact_order (inc : Bool) (p : Nat) (xs : List Chunk) :
    (place inc p xs).map Slot.claim = xs.join := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    rw [place,List.map_append,ih]
    have h : (chunkSlots inc p x).map Slot.claim = x := by
      rw [chunkSlots,List.map_map]
      exact origins _ _ _
    rw [h]; rfl

theorem bounded {inc : Bool} {p : Nat} {xs : List Chunk} (ok : fits inc p xs) :
    p ≤ last inc p xs ∧ last inc p xs < 2^64 ∧
    (∀ r ∈ place inc p xs, p ≤ r.start ∧ r.start % r.claim.input.align = 0 ∧
      r.start+r.claim.len ≤ last inc p xs) ∧ (place inc p xs).Pairwise ordered := by
  induction xs generalizing p with
  | nil => simpa [place,last,fits] using ok
  | cons x xs ih =>
    simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨hx,_⟩,_⟩,rest⟩ := ok
    obtain ⟨bound,top,each,ord⟩ := ih rest
    have le : p ≤ stop inc p x := Nat.le_trans (boundary p x).1 (Nat.le_add_right _ _)
    rw [place]
    refine ⟨Nat.le_trans le bound,top,?_,List.pairwise_append.mpr ⟨file_order hx p,ord,?_⟩⟩
    · intro r hr
      rcases List.mem_append.mp hr with a|a
      · obtain ⟨l,m,h⟩ := file hx _ _ a
        exact ⟨l,m,Nat.le_trans h bound⟩
      · exact ⟨Nat.le_trans le (each r a).1,(each r a).2⟩
    · intro a ha b hb
      exact Nat.le_trans (file hx _ _ ha).2.2 (each _ hb).1

theorem schedule {inc : Bool} {p : Nat} {xs : List Chunk} (ok : fits inc p xs)
    {writes : List Slot} (schedule : writes.Perm (place inc p xs)) :
    (writes.map Slot.claim).Perm xs.join ∧
    ∀ a ∈ writes, ∀ b ∈ writes, a ≠ b → ordered a b ∨ ordered b a := by
  refine ⟨by rw [← exact_order inc p xs]; exact schedule.map _,?_⟩
  intro a ha b hb ne
  have h := (bounded ok).2.2.2
  have helper (ys : List Slot) (hh : ys.Pairwise ordered) (aa : a ∈ ys) (bb : b ∈ ys) :
      ordered a b ∨ ordered b a := by
    induction ys with
    | nil => contradiction
    | cons y ys ih =>
      obtain ⟨hd,tl⟩ := List.pairwise_cons.mp hh
      rcases List.mem_cons.mp aa with ea|ha1 <;> rcases List.mem_cons.mp bb with eb|hb1
      · exact False.elim (ne (ea.trans eb.symm))
      · exact .inl (ea.symm ▸ hd _ hb1)
      · exact .inr (eb.symm ▸ hd _ ha1)
      · exact ih tl ha1 hb1
  exact helper _ h (schedule.mem_iff.mp ha) (schedule.mem_iff.mp hb)

end Relr.Dynamic.Shard
