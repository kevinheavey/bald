import PeSlots
import PeSpots

/-! What threads write to the placements of all objects. See clanker-docs/pe-link-claim.md.

A write returns only if its row is there once all threads are done. That each section has one writer, and that nobody touches what has none, is what
the contract of the unsafe functions asks for: `Written` has both. -/
open Aeneas Aeneas.Std Result bald_pe_placements PartialLoop
open bald_pe_write_plan (Placement)
open bald_pe_write_types (InputSectionRef)
open PeMoves (Kept)
open PeStays (sections)
open PeSlots (Counted get_ok)
open PeSpots (place)
namespace PeWritten

/-- The writers of placements `before`, which are `after` at the end. -/
noncomputable def shared (before after : Placements) : Writer := ⟨before.slots,(before.stored.slice,fun j x => open Classical in decide (after.stored.val[j.val]? = some x))⟩

/-- The slots of an object are as Bald makes them. -/
structure Good (p : Placements) : Prop where
  counted : Counted p.slots.blocks.val
  whole : (sections 0 p.slots.blocks.val).length ≤ Std.Usize.max

/-- `w` are the writers of the objects' placements `before`, which are `after` at the end. -/
structure Sharing (w : Writers) (before after : List Placements) : Prop where
  writers : w.val = List.zipWith shared before after
  slots : ∀ (o : Nat) (p q : Placements), before[o]? = some p → after[o]? = some q → q.slots = p.slots
  good : ∀ p ∈ before, Good p

/-- Section `n` of object `o` has `x` before and `y` at the end, in a slot of its own. -/
structure Slot (before after : List Placements) (o n : Nat) (x y : Placement) : Prop where
  is : ∃ p q j, before[o]? = some p ∧ after[o]? = some q ∧ (sections 0 p.slots.blocks.val).idxOf? n = some j ∧ p.stored.val[j]? = some x ∧ q.stored.val[j]? = some y

theorem Slot.place_was {before after : List Placements} {o n : Nat} {x y : Placement} (h : Slot before after o n x y) (kept : Kept x) :
    (before[o]?).bind (place · n) = some (x.out.val,x.off.val) := by
  obtain ⟨p,q,j,hp,_,hj,hx,_⟩ := h.is
  simp [hp,place,hj,hx,kept]

variable {w : Writers} {before after : List Placements}

theorem Slot.place_is (sharing : Sharing w before after) {o n : Nat} {x y : Placement} (h : Slot before after o n x y) (kept : Kept y) :
    (after[o]?).bind (place · n) = some (y.out.val,y.off.val) := by
  obtain ⟨p,q,j,hp,hq,hj,_,hy⟩ := h.is
  simp [hq,place,sharing.slots _ _ _ hp hq,hj,hy,kept]

private theorem find_ok (sharing : Sharing w before after) (input : InputSectionRef) : Gives (w.find input) fun r => ∃ p q, before[(UScalar.cast .Usize input.object : Std.Usize).val]? = some p ∧
    after[(UScalar.cast .Usize input.object : Std.Usize).val]? = some q ∧ r.1 = (shared p q).stored ∧
    (sections 0 p.slots.blocks.val).idxOf? (UScalar.cast .Usize input.section : Std.Usize).val = some r.2.val ∧ r.2.val < p.stored.val.length := by
  unfold Writers.find
  refine Gives.step fun oi h1 => Gives.step fun i h2 => Gives.step fun x h3 => Gives.step fun si h4 => Gives.step fun n h5 => Gives.step fun o h6 => Gives.step fun slot h7 =>
    Gives.step fun ⟨len,_⟩ h8 => Gives.step fun _ h9 => Gives.ret ?_
  obtain rfl : input.object = oi := SliceParts.ok_same h1
  obtain rfl : UScalar.cast .Usize input.object = i := SliceParts.ok_same h2
  obtain rfl : input.section = si := SliceParts.ok_same h4
  obtain rfl : UScalar.cast .Usize input.section = n := SliceParts.ok_same h5
  have at_ := got _ h3
  rw [sharing.writers,List.getElem?_zipWith] at at_
  split at at_
  · rename_i p q hp hq
    cases at_
    refine ⟨p,q,hp,hq,rfl,?_,?_⟩
    rotate_left
    · obtain ⟨rfl,_⟩ := Prod.mk.inj (SliceParts.ok_same h8)
      unfold massert at h9
      split at h9
      · rename_i lt; have lt : slot.val < p.stored.slice.val.length := by simpa [shared] using lt
        exact lt
      · simp at h9
    have good := sharing.good p (List.mem_of_getElem? hp)
    have is := get_ok p.slots (UScalar.cast .Usize input.section) good.counted good.whole o h6
    cases o with
    | none => simp [core.option.Option.expect] at h7
    | some s =>
      obtain rfl : s = slot := by simpa [core.option.Option.expect] using h7
      exact is.symm
  · cases at_

private theorem wrote {p q : Placements} {slot : Std.Usize} {y : Placement} {u : Unit} (ran : bald_parallel_write.SharedMut.write (shared p q).stored slot y = ok u) :
    q.stored.val[slot.val]? = some y := by
  unfold bald_parallel_write.SharedMut.write at ran
  split at ran
  · rename_i yes; simpa [shared] using yes
  · simp at ran

/-- **A section that a thread writes has that placement at the end.** -/
theorem write_ok (sharing : Sharing w before after) (input : InputSectionRef) (y : Placement) : Gives (w.write input y) fun _ => ∃ x,
    Slot before after (UScalar.cast .Usize input.object : Std.Usize).val (UScalar.cast .Usize input.section : Std.Usize).val x y := by
  unfold Writers.write
  refine Gives.step fun ⟨stored,slot⟩ h => ?_
  obtain ⟨p,q,hp,hq,rfl,hj,lt⟩ := find_ok sharing input _ h
  dsimp only at hj lt ⊢
  intro _ ran
  exact ⟨p.stored.val[slot.val],⟨p,q,slot.val,hp,hq,hj,List.getElem?_eq_getElem lt,wrote ran⟩⟩

/-- **One that a thread places is there at the end,** and the rest of its placement stays. -/
theorem place_ok (sharing : Sharing w before after) (input : InputSectionRef) (out : Std.U32) (off : Std.U64) : Gives (w.place input out off) fun _ => ∃ x,
    Slot before after (UScalar.cast .Usize input.object : Std.Usize).val (UScalar.cast .Usize input.section : Std.Usize).val x {x with out, off} := by
  unfold Writers.place
  refine Gives.step fun ⟨stored,slot⟩ h => Gives.step fun x hx => ?_
  obtain ⟨p,q,hp,hq,rfl,hj,lt⟩ := find_ok sharing input _ h
  dsimp only at hx hj ⊢
  intro _ ran
  have hx : p.stored.val[slot.val]? = some x := by
    unfold bald_parallel_write.SharedMut.read at hx
    split at hx
    · rename_i y hy
      cases SliceParts.ok_same hx
      exact hy
    · simp at hx
  exact ⟨x,⟨p,q,slot.val,hp,hq,hj,hx,wrote ran⟩⟩

/-! ## The two passes -/

/-- The object and the number of a section. -/
def number (i : InputSectionRef) : Nat × Nat := ((UScalar.cast .Usize i.object : Std.Usize).val,(UScalar.cast .Usize i.section : Std.Usize).val)

/-- Where section `at_.2` of object `at_.1` is. -/
noncomputable def spot (all : List Placements) (at_ : Nat × Nat) : Option (Nat × Nat) := (all[at_.1]?).bind (place · at_.2)

/-- What `place_with_roots` does with the offsets: threads place each of `rows`, and leave the others. -/
structure Placed (before after : List Placements) (rows : List (InputSectionRef × Std.U32 × Std.U64)) : Prop where
  ran : ∃ w, Sharing w before after ∧ ∀ r ∈ rows, w.place r.1 r.2.1 r.2.2 = ok ()
  rest : ∀ at_, (∀ r ∈ rows, number r.1 ≠ at_) → spot after at_ = spot before at_

/-- **Each contribution is where its offset says.** -/
theorem Placed.each {rows : List (InputSectionRef × Std.U32 × Std.U64)} (h : Placed before after rows) {r : InputSectionRef × Std.U32 × Std.U64} (mem : r ∈ rows)
    (kept : (spot before (number r.1)).isSome = true) : spot after (number r.1) = some (r.2.1.val,r.2.2.val) := by
  obtain ⟨w,sharing,ran⟩ := h.ran
  obtain ⟨x,slot⟩ := place_ok sharing r.1 r.2.1 r.2.2 _ (ran r mem)
  have keeps : Kept x := by
    obtain ⟨p,q,j,hp,_,hj,hx,_⟩ := slot.is
    unfold spot at kept
    by_cases k : Kept x
    · exact k
    · have : place p (number r.1).2 = none := by unfold place number; rw [hj]; simp [hx,k]
      rw [show before[(number r.1).1]? = some p from hp,Option.bind_some,this] at kept
      cases kept
  exact slot.place_is sharing (y := {x with out := r.2.1, off := r.2.2}) keeps

/-- What it does with folded sections: each gets the placement of the one that it is equal to. -/
structure Copied (before after : List Placements) (rows : List (InputSectionRef × Placement)) : Prop where
  ran : ∃ w, Sharing w before after ∧ ∀ r ∈ rows, w.write r.1 r.2 = ok ()
  rest : ∀ at_, (∀ r ∈ rows, number r.1 ≠ at_) → spot after at_ = spot before at_

/-- **A folded section is where the other one is.** -/
theorem Copied.each {rows : List (InputSectionRef × Placement)} (h : Copied before after rows) {r : InputSectionRef × Placement} (mem : r ∈ rows) (kept : Kept r.2) :
    spot after (number r.1) = some (r.2.out.val,r.2.off.val) := by
  obtain ⟨w,sharing,ran⟩ := h.ran
  obtain ⟨x,slot⟩ := write_ok sharing r.1 r.2 _ (ran r mem)
  exact slot.place_is sharing kept

#print axioms place_ok
#print axioms write_ok
#print axioms Placed.each
#print axioms Copied.each

end PeWritten
