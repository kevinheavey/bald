import PeStays

/-! What moving placements does to the layout in the claim's words: where each section of an object is before and after. See clanker-docs/pe-link-claim.md. -/
open Aeneas Aeneas.Std Result bald_pe_placements PartialLoop
open bald_pe_write_plan (Placement)
open PeMoves PeStays
namespace PeSpots

open Classical in
/-- Where section `n` of an object is: its output section, and the offset there. -/
noncomputable def place (p : Placements) (n : Nat) : Option (Nat × Nat) :=
  ((sections 0 p.slots.blocks.val).idxOf? n).bind fun j => (p.stored.val[j]?).bind fun x => if Kept x then some (x.out.val,x.off.val) else none

/-- What changes every place by `g` changes where each section is by `g`. -/
theorem through {p q : Placements} (g : Nat → Nat × Nat → Nat × Nat) (slots : q.slots = p.slots) (len : q.stored.val.length = p.stored.val.length)
    (each : ∀ (j : Nat) (x : Placement), p.stored.val[j]? = some x → ∃ y, q.stored.val[j]? = some y ∧ (Kept y ↔ Kept x) ∧
      ∀ n, (sections 0 p.slots.blocks.val)[j]? = some n → Kept x → (y.out.val,y.off.val) = g n (x.out.val,x.off.val)) (n : Nat) : place q n = (place p n).map (g n) := by
  unfold place
  rw [slots]
  cases at_ : (sections 0 p.slots.blocks.val).idxOf? n with
  | none => rfl
  | some j =>
    have there : (sections 0 p.slots.blocks.val)[j]? = some n := by
      obtain ⟨h,e,_⟩ := List.idxOf?_eq_some_iff.mp at_
      rw [List.getElem?_eq_getElem h]; simpa using e
    simp only [Option.bind_some]
    cases old : p.stored.val[j]? with
    | none => rw [List.getElem?_eq_none (by have := List.getElem?_eq_none_iff.mp old; omega)]; rfl
    | some x =>
      obtain ⟨y,hy,kept,moved⟩ := each j x old
      rw [hy]
      simp only [Option.bind_some]
      by_cases k : Kept x
      · rw [ite_eq_left k,ite_eq_left (kept.mpr k),moved n there k]; rfl
      · rw [ite_eq_right k,ite_eq_right (fun h => k (kept.mp h))]; rfl

private theorem related {R : Placement → Placement → Prop} {a b : List Placement} (h : List.Forall₂ R a b) (j : Nat) (x : Placement) (hj : a[j]? = some x) : ∃ y, b[j]? = some y ∧ R x y := by
  induction h generalizing j with
  | nil => simp at hj
  | cons one _ ih =>
    cases j with
    | zero => cases hj; exact ⟨_,rfl,one⟩
    | succ j => exact ih j hj

private theorem same_out (a b : Std.U32) : a = b ↔ a.val = b.val := ⟨fun h => h ▸ rfl,UScalar.eq_of_val_eq⟩

/-- The place that a section had, and the one that it has now. -/
theorem seen {R : Placement → Placement → Prop} {p q : Placements} (slots : q.slots = p.slots) (all : List.Forall₂ R p.stored.val q.stored.val) (keeps : ∀ x y, R x y → Kept x → Kept y)
    {n o i : Nat} (at_ : place p n = some (o,i)) : ∃ x y, Kept x ∧ x.out.val = o ∧ x.off.val = i ∧ R x y ∧ place q n = some (y.out.val,y.off.val) := by
  unfold place at at_ ⊢
  rw [slots]
  cases there : (sections 0 p.slots.blocks.val).idxOf? n with
  | none => rw [there] at at_; cases at_
  | some j =>
    rw [there] at at_
    simp only [Option.bind_some] at at_ ⊢
    cases old : p.stored.val[j]? with
    | none => rw [old] at at_; cases at_
    | some x =>
      rw [old] at at_
      simp only [Option.bind_some] at at_
      split at at_
      · rename_i kept
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj at_)
        obtain ⟨y,hy,rel⟩ := related all j x old
        exact ⟨x,y,kept,rfl,rfl,rel,by rw [hy]; simp only [Option.bind_some]; rw [ite_eq_left (keeps x y rel kept)]⟩
      · cases at_

/-- `Placements::shift` is `Packed.Step.shift` for the sections of an object. -/
theorem shift_place (p : Placements) (out : Std.U32) (start by_ : Std.U64) : Gives (p.shift out start by_) fun r => r.1 = some () →
    ∀ n, place r.2 n = (place p n).map fun (o,q) => if o = out.val ∧ start.val ≤ q then (o,q+by_.val) else (o,q) := by
  refine (shift_ok p out start by_).imp fun r h some_ => ?_
  obtain ⟨all,slots,_⟩ := h some_
  refine through (fun _ x => if x.1 = out.val ∧ start.val ≤ x.2 then (x.1,x.2+by_.val) else x) slots all.length_eq.symm fun j x hj => ?_
  obtain ⟨y,hy,rel⟩ := related all j x hj
  refine ⟨y,hy,?_,fun n _ kept => ?_⟩
  · by_cases k : Kept x
    · exact iff_of_true (rel.place k).1 k
    · rw [rel.2 fun h => k h.1]
  · by_cases c : x.out = out ∧ start.val ≤ x.off.val
    · obtain ⟨e,sum⟩ := rel.1 ⟨kept,c⟩
      rw [ite_eq_left ⟨(same_out _ _).mp c.1,c.2⟩,sum,e]
    · rw [ite_eq_right (fun h => c ⟨(same_out _ _).mpr h.1,h.2⟩),rel.2 fun h => c h.2]

/-- `Placements::join` is `Packed.Step.merge`. -/
theorem join_place (p : Placements) (source target : Std.U32) (by_ : Std.U64) : Gives (p.join source target by_) fun r => r.1 = some () →
    ∀ n, place r.2 n = (place p n).map fun (o,q) => if o = source.val then (target.val,by_.val+q) else (o,q) := by
  refine (join_ok p source target by_).imp fun r h some_ => ?_
  obtain ⟨all,slots,_⟩ := h some_
  refine through (fun _ x => if x.1 = source.val then (target.val,by_.val+x.2) else x) slots all.length_eq.symm fun j x hj => ?_
  obtain ⟨y,hy,rel⟩ := related all j x hj
  refine ⟨y,hy,?_,fun n _ kept => ?_⟩
  · by_cases k : Kept x
    · exact iff_of_true (rel.place k).1 k
    · rw [rel.2 fun h => k h.1]
  · by_cases c : x.out = source
    · obtain ⟨e,sum⟩ := rel.1 ⟨kept,c⟩
      rw [ite_eq_left ((same_out _ _).mp c),sum,e,Nat.add_comm]
    · rw [ite_eq_right (fun h => c ((same_out _ _).mpr h)),rel.2 fun h => c h.2]

/-- `Placements::send` follows many merges at once. By `Trail.merge` that is one `Packed.Step.merge` after another. -/
theorem send_place (p : Placements) (moved : Slice (Std.U32 × Std.U64)) (moves : List (Option (Std.U32 × Std.U64)))
    (trails : ∀ (o : Std.U32) (t : Std.U32 × Std.U64), moved.val[o.val]? = some t → Trail moves o t.1 t.2.val) : Gives (p.send moved) fun r => r.1 = some () →
    ∀ n o q, place p n = some (o,q) → ∃ (a t : Std.U32) (by_ : Nat), a.val = o ∧ Trail moves a t by_ ∧ place r.2 n = some (t.val,q+by_) := by
  refine (send_ok p moved).imp fun r h some_ => ?_
  obtain ⟨all,slots,_⟩ := h some_
  intro n o q at_
  obtain ⟨x,y,kept,rfl,rfl,rel,now⟩ := seen slots all (fun x y rel k => by obtain ⟨t,_,e,_⟩ := rel.1 k; rw [e]; exact k) at_
  obtain ⟨t,ht,e,sum⟩ := rel.1 kept
  exact ⟨x.out,t.1,t.2.val,rfl,trails _ _ ht,by rw [now,sum,e]⟩

/-- `Placements::spread`: up by what the breaks say. `far_last` makes one `Packed.Step.shift` of each break. -/
theorem spread_place (p : Placements) (out : Std.U32) (breaks : Slice (Std.U64 × Std.U64)) (sorted : breaks.val.Pairwise fun a b => a.1.val ≤ b.1.val) :
    Gives (p.spread out breaks) fun r => r.1 = some () → ∀ n, place r.2 n = (place p n).map fun (o,q) => if o = out.val then (o,q+far breaks.val q) else (o,q) := by
  refine (spread_ok p out breaks sorted).imp fun r h some_ => ?_
  obtain ⟨all,slots,_⟩ := h some_
  refine through (fun _ x => if x.1 = out.val then (x.1,x.2+far breaks.val x.2) else x) slots all.length_eq.symm fun j x hj => ?_
  obtain ⟨y,hy,rel⟩ := related all j x hj
  refine ⟨y,hy,?_,fun n _ kept => ?_⟩
  · by_cases k : Kept x ∧ x.out = out
    · rw [(rel.1 k).1]; exact Iff.rfl
    · rw [rel.2 k]
  · by_cases c : x.out = out
    · obtain ⟨e,sum⟩ := rel.1 ⟨kept,c⟩
      rw [ite_eq_left ((same_out _ _).mp c),sum,e]
    · rw [ite_eq_right (fun h => c ((same_out _ _).mpr h)),rel.2 fun h => c h.2]

/-- `Placements::shift_but` is `Packed.Step.shift` too, for all but the sections that stay. -/
theorem shift_but_place {F : Type} {fn : core.ops.function.Fn F Std.Usize Bool} {f : F} {stays : Nat → Bool} (call : ∀ i, fn.call f i = ok (stays i.val)) (p : Placements) (out : Std.U32)
    (start by_ : Std.U64) (room : 64*p.slots.blocks.val.length+64 ≤ Std.Usize.max) : Gives (p.shift_but fn out start by_ f) fun r => r.1 = some () →
    ∀ n, place r.2 n = (place p n).map fun (o,q) => if o = out.val ∧ start.val ≤ q ∧ stays n = false then (o,q+by_.val) else (o,q) := by
  refine (shift_but_ok call p out start by_ room).imp fun r h some_ => ?_
  obtain ⟨slots,_,len,all⟩ := h some_
  refine through (fun n x => if x.1 = out.val ∧ start.val ≤ x.2 ∧ stays n = false then (x.1,x.2+by_.val) else x) slots len fun j x hj => ?_
  obtain ⟨y,hy,rel⟩ := all j x hj
  refine ⟨y,hy,?_,fun n there kept => ?_⟩
  · by_cases k : Kept x ∧ x.out = out ∧ start.val ≤ x.off.val ∧ ((sections 0 p.slots.blocks.val)[j]?).elim true stays = false
    · rw [(rel.1 k).1]; exact Iff.rfl
    · rw [rel.2 k]
  · rw [there] at rel
    by_cases c : x.out = out ∧ start.val ≤ x.off.val ∧ stays n = false
    · obtain ⟨e,sum⟩ := rel.1 ⟨kept,c⟩
      rw [ite_eq_left ⟨(same_out _ _).mp c.1,c.2⟩,sum,e]
    · rw [ite_eq_right (fun h => c ⟨(same_out _ _).mpr h.1,h.2⟩),rel.2 fun h => c h.2]

/-- `Placements::relocate` is `Packed.Step.repack`, with the places that `pack` gave. -/
theorem relocate_place {F : Type} {fn : core.ops.function.Fn F Std.U64 (Option Std.U64)} {f : F} {to_ : Std.U64 → Option Std.U64} (call : ∀ o, fn.call f o = ok (to_ o)) (p : Placements)
    (source target : Std.U32) : Gives (p.relocate fn source target f) fun r =>
    ∀ n o q, place p n = some (o,q) → ∃ a : Std.U64, a.val = q ∧ place r n = some (if o = source.val then (to_ a).elim (o,q) fun b => (target.val,b.val) else (o,q)) := by
  refine (relocate_ok call p source target).imp fun r ⟨all,slots,_⟩ n o q at_ => ?_
  have keeps : ∀ x y, Relocated source target to_ x y → Kept x → Kept y := fun x y rel k => by
    by_cases c : x.out = source
    · cases h : to_ x.off with
      | none => rw [rel.2 fun no => by rw [h] at no; simp at no]; exact k
      | some b => rw [rel.1 b k c h]; exact k
    · rw [rel.2 fun no => c no.2.1]; exact k
  obtain ⟨x,y,kept,rfl,rfl,rel,now⟩ := seen slots all keeps at_
  refine ⟨x.off,rfl,?_⟩
  rw [now]
  by_cases c : x.out = source
  · rw [ite_eq_left ((same_out _ _).mp c)]
    cases h : to_ x.off with
    | none => rw [rel.2 fun no => by rw [h] at no; simp at no]; rfl
    | some b => rw [rel.1 b kept c h]; rfl
  · rw [ite_eq_right (fun h => c ((same_out _ _).mpr h)),rel.2 fun no => c no.2.1]

#print axioms shift_place
#print axioms join_place
#print axioms send_place
#print axioms spread_place
#print axioms shift_but_place
#print axioms relocate_place
end PeSpots
