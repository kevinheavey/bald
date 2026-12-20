import RelrRowStore

/-! Observe the actual result of the replacement editor at one application
word. Use the reservation returned by the editor for the table's extent. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.Edit
open decode Reader Replay History

def locations (b : Snapshot) := locate (imageFromBytes b.input) b.layout

def inputs (b : Snapshot) (e : Request) (xs : List Nat) :=
  kept e xs ++ placed (locations b) e.kind e.rows.val

def canPublish (b : Snapshot) (e : Request) (xs : List Nat) : Prop :=
  allMapped (locations b) e.kind e.rows.val ∧
    (data (inputs b e xs)).length ≤ b.layout.relr.capacity.val

def accepted (r : Report) := ∃ pair, r.1 = .Ok pair

def tableBytes (b : Snapshot) :=
  Store.read (file b.input) b.layout.relr.offset.val b.layout.relr.used.val

def loaded (b : Snapshot) (q pos bias : Nat) :=
  (readWire 8 false (tableBytes b)).foldl (relocate 8 bias)
    (fun _ => field b.input pos 8) q

def nextImage (b : Snapshot) (e : Request) := Replay.advance b (predictOne b e)

def staged (b : Snapshot) (e : Request) (q x : Nat) :=
  e.rows.val.foldl (update (locations b) e.kind q) x

/-- The header and queue preflight conditions come from replay. These
additional hypotheses concern only the watched word and its prior value. -/
structure Watch (b : Snapshot) (e : Request) (t : Tags) (xs : List Nat) (q pos x : Nat) : Prop where
  fits : pos + 8 ≤ b.input.val.length
  disjoint : Separated (locations b) e.kind e.rows.val q pos
  before : Store.read (Store.queue (file b.input) (writes (queue e.prior))) pos 8 = octets 8 x
  small : x < modulus 8
  away : let bs := data (inputs b e xs)
         Away pos (publication t (resized b.layout.relr bs.length) bs)

theorem publicationResult (b : Snapshot) (e : Request) (t : Tags) (xs : List Nat)
    (read : expectedTable (imageFromBytes b.input) = .found t xs)
    (q pos x : Nat) (watch : Watch b e t xs q pos x) (admitEdit : Admissible b [e]) :
    (accepted (predictOne b e) ↔ canPublish b e xs) ∧
    (¬canPublish b e xs → nextImage b e = b) ∧
    (canPublish b e xs →
      tableBytes (nextImage b e) = data (inputs b e xs) ∧
      field (nextImage b e).input pos 8 = staged b e q x) := by
  let bs := data (inputs b e xs)
  let a := resized b.layout.relr bs.length
  let extra := adds (locations b) e.kind e.rows.val
  let prior := queue e.prior
  let qs := prior ++ extra ++ publication t a bs
  have allowed : ∀ pair, (predictOne b e).1 = .Ok pair → Allowed b.input (predictOne b e).2.2 :=
    admitEdit.2.2.1
  have eq : predictOne b e =
      if allMapped (locations b) e.kind e.rows.val then
        if bs.length ≤ b.layout.relr.capacity.val then
          updated b.layout (.Ok (e.rows.val.filter fun r => !decide (packs e.kind r), a), qs)
        else (.Err full, b.layout, prior)
      else (.Err missing, b.layout, prior) := by
    by_cases mapped : allMapped (locations b) e.kind e.rows.val
    · by_cases fits : bs.length ≤ b.layout.relr.capacity.val <;>
        simp only [predictOne, read, Edit.forecast, planned, locations, bs, inputs, kept, a,
          qs, prior, extra] at mapped fits ⊢ <;> simp [mapped, fits, updated]
    · unfold locations at mapped
      simp [predictOne, read, Edit.forecast, planned, locations, mapped, updated, prior]
  unfold nextImage canPublish
  rw [eq] at allowed ⊢
  split
  · rename_i mapped
    split
    · rename_i fits
      simp only [mapped, fits, ite_true] at allowed
      have ok : Allowed b.input qs := allowed _ rfl
      have len : a.used.val = bs.length := by
        have bound : b.layout.relr.capacity.val < 2^64 := b.layout.relr.capacity.bv.isLt
        exact Nat.mod_eq_of_lt (show bs.length < 2^64 by omega)
      refine ⟨⟨fun _ => ⟨mapped, fits⟩, fun _ => ⟨_, rfl⟩⟩,
        fun h => False.elim (h ⟨mapped, fits⟩), fun _ => ⟨?_, ?_⟩⟩
      · change Store.read (file (save b.input qs)) a.offset.val a.used.val = _
        rw [len]
        exact savedTable b.input (prior ++ extra) t a (inputs b e xs) ok
      · exact savedAddend b.input prior (publication t a bs) _ _ _ q pos x watch.fits
          watch.disjoint watch.away watch.before watch.small
    · rename_i short
      change ¬(data (inputs b e xs)).length ≤ b.layout.relr.capacity.val at short
      simp [accepted, short, Replay.advance]
  · rename_i missing
    simp [accepted, missing, Replay.advance]

/-- Check a malformed prior table separately from an absent one. The latter
may legitimately return residual rows without allocating a packed table. -/
theorem unreadable (b : Snapshot) (e : Request) (msg : String)
    (bad : expectedTable (imageFromBytes b.input) = .malformed msg) :
    ¬accepted (predictOne b e) ∧ nextImage b e = b := by
  simp [nextImage, accepted, predictOne, bad, Edit.forecast, Replay.advance]

#print axioms publicationResult
#print axioms unreadable
end Relr.Extracted.Edit
