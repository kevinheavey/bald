import PeWritePlan
import AlignUp
import Straight
import PeLinkRoom

/-! What Bald puts at the end of an output section: one thing, or all of another section. See clanker-docs/pe-link-claim.md. -/
open Aeneas Aeneas.Std Result bald_pe_write_plan
open AlignUp RunPacking PeLink.Meaning
namespace PeAppend

-- The two overflow modes need different ones.
set_option linter.unusedSimpArgs false

/-- `size` bytes from `p` on are new in `os'`, behind all that `os` had. -/
structure Behind (os os' : OutSec) (align size p : Nat) : Prop where
  after : os.size.val ≤ p
  size : os'.size.val = p+size
  offset : align ∣ p
  align : align ∣ os'.align.val
  keeps : os.align.val ∣ os'.align.val
  power : Power os'.align

private theorem upward (x a : Std.U64) (h : Power a) : ∃ r : Option Std.U64, bald_arithmetic.checked_align_up_pow2 x a = ok r ∧ ∀ p : Std.U64, r = some p → x.val ≤ p.val ∧ a.val ∣ p.val := by
  have two : core.num.U64.is_power_of_two a = ok true := by
    simp only [core.num.U64.is_power_of_two,UScalar.is_power_of_two,(power_iff a).mpr h,decide_true]
  obtain ⟨m,minus,minus',mv⟩ := Straight.minus64 a 1#u64 (by have := h.pos; show 1 ≤ a.val; omega)
  have mv : m.val = a.val-1 := by simpa using mv
  have sum := Std.U64.checked_add_bv_spec x m
  cases e : Std.U64.checked_add x m with
  | none => exact ⟨none,by simp [bald_arithmetic.checked_align_up_pow2,bald_arithmetic.Pow2Alignment.new,bald_arithmetic.Pow2Alignment.checked_align_up,two,minus,minus',e,lift],by simp⟩
  | some y =>
    rw [e] at sum
    refine ⟨some (y &&& ~~~m),by simp [bald_arithmetic.checked_align_up_pow2,bald_arithmetic.Pow2Alignment.new,bald_arithmetic.Pow2Alignment.checked_align_up,
      bald_arithmetic.Pow2Alignment.align_down,two,minus,minus',e,lift],?_⟩
    rintro p ⟨⟩
    rw [masked h mv sum.2.1]
    obtain ⟨le,dvd,_⟩ := up_spec h.pos x.val
    exact ⟨le,Nat.dvd_of_mod_eq_zero dvd⟩

private theorem max_power {a b : Std.U64} (ha : Power a) (hb : Power b) : Power (core.cmp.impls.OrdU64.max a b) ∧ a.val ∣ (core.cmp.impls.OrdU64.max a b).val ∧
    b.val ∣ (core.cmp.impls.OrdU64.max a b).val := by
  have v : (core.cmp.impls.OrdU64.max a b).val = max a.val b.val := by simp
  rcases Nat.le_total a.val b.val with le | le
  · have : core.cmp.impls.OrdU64.max a b = b := UScalar.eq_of_val_eq (by omega)
    rw [this]; exact ⟨hb,ha.dvd hb le,Nat.dvd_refl _⟩
  · have : core.cmp.impls.OrdU64.max a b = a := UScalar.eq_of_val_eq (by omega)
    rw [this]; exact ⟨ha,Nat.dvd_refl _,hb.dvd ha le⟩

/-- **One thing goes to the end.** `None` says that the section gets too large. -/
theorem append_ok (os : OutSec) (align size : Std.U64) (aligned : Power os.align) (h : Power align) :
    ∃ r os', os.append align size = ok (r,os') ∧ ∀ p : Std.U64, r = some p → Behind os os' align.val size.val p.val ∧ os' = {os with size := os'.size, align := os'.align} := by
  obtain ⟨r,up,spec⟩ := upward os.size align h
  unfold OutSec.append
  rw [up]
  cases r with
  | none => exact ⟨none,os,by simp [core.option.Try.branch,core.option.FromResidual.from_residual],by simp⟩
  | some p =>
    obtain ⟨after,dvd⟩ := spec p rfl
    have sum := Std.U64.checked_add_bv_spec p size
    cases e : Std.U64.checked_add p size with
    | none => exact ⟨none,os,by simp [core.option.Try.branch,core.option.FromResidual.from_residual,e,lift],by simp⟩
    | some y =>
      rw [e] at sum
      refine ⟨some p,_,by simp only [core.option.Try.branch,bind_ok,e,lift]; rfl,?_⟩
      rintro q ⟨⟩
      obtain ⟨power,keeps,more⟩ := max_power aligned h
      exact ⟨⟨after,sum.2.1,dvd,more,keeps,power⟩,rfl⟩

/-- **All of a section goes to the end.** -/
theorem section_ok (os source : OutSec) (aligned : Power os.align) (h : Power source.align) :
    ∃ r os', os.append_section source = ok (r,os') ∧ ∀ p : Std.U64, r = some p → Behind os os' source.align.val source.size.val p.val := by
  obtain ⟨i,raw⟩ : ∃ i, source.raw_size = ok i := by unfold OutSec.raw_size; split <;> exact ⟨_,rfl⟩
  obtain ⟨j,raw'⟩ : ∃ i, os.raw_size = ok i := by unfold OutSec.raw_size; split <;> exact ⟨_,rfl⟩
  obtain ⟨r,os1,run,spec⟩ := append_ok os source.align source.size aligned h
  unfold OutSec.append_section
  simp only [raw',run,bind_ok]
  cases r with
  | none => exact ⟨none,os1,by simp [core.option.Try.branch,core.option.FromResidual.from_residual],by simp⟩
  | some p =>
    obtain ⟨good,_⟩ := spec p rfl
    by_cases zero : i = 0#u64
    · exact ⟨some p,{os1 with has_raw := os1.has_raw || source.has_raw, initialized_size := some (core.cmp.impls.OrdU64.max j 0#u64)},
        by simp [core.option.Try.branch,zero,lift,raw],by rintro q ⟨⟩; exact ⟨good.after,good.size,good.offset,good.align,good.keeps,good.power⟩⟩
    · cases e : Std.U64.checked_add p i with
      | none => exact ⟨none,os1,by simp [core.option.Try.branch,core.option.FromResidual.from_residual,zero,e,lift,raw],by simp⟩
      | some y =>
        exact ⟨some p,{os1 with has_raw := os1.has_raw || source.has_raw, initialized_size := some (core.cmp.impls.OrdU64.max j y)},
          by simp [core.option.Try.branch,zero,e,lift,raw],
          by rintro q ⟨⟩; exact ⟨good.after,good.size,good.offset,good.align,good.keeps,good.power⟩⟩

/-- `size` bytes from `p` on have room in `os'`, if all from `start` on goes up by `by_`. -/
structure Between (os os' : OutSec) (align size start p by_ : Nat) : Prop where
  from_ : start ≤ p
  room : p+size ≤ start+by_
  grown : os'.size.val = os.size.val+by_
  offset : align ∣ p
  align : align ∣ os'.align.val
  keeps : os.align.val ∣ os'.align.val
  moved : os'.align.val ∣ by_
  power : Power os'.align

/-- **One thing goes in between.** -/
theorem insert_ok (os : OutSec) (start align size : Std.U64) (aligned : Power os.align) (h : Power align) :
    ∃ r os', os.insert start align size = ok (r,os') ∧ ∀ p by_ : Std.U64, r = some (p,by_) → Between os os' align.val size.val start.val p.val by_.val := by
  obtain ⟨power,keeps,more⟩ := max_power aligned h
  obtain ⟨r,up,spec⟩ := upward start align h
  unfold OutSec.insert
  simp only [lift,bind_ok,up]
  cases r with
  | none => exact ⟨none,_,by simp [core.option.Try.branch,core.option.FromResidual.from_residual]; rfl,by simp⟩
  | some p =>
    obtain ⟨after,dvd⟩ := spec p rfl
    have sum := Std.U64.checked_add_bv_spec p size
    cases e : Std.U64.checked_add p size with
    | none => exact ⟨none,_,by simp [core.option.Try.branch,core.option.FromResidual.from_residual,e]; rfl,by simp⟩
    | some y =>
      rw [e] at sum
      have yv : y.val = p.val+size.val := sum.2.1
      obtain ⟨d,minus,minus',dv⟩ := Straight.minus64 y start (by omega)
      obtain ⟨r2,up2,spec2⟩ := upward d _ power
      cases r2 with
      | none => exact ⟨none,_,by simp [core.option.Try.branch,core.option.FromResidual.from_residual,e,minus,minus',up2]; rfl,by simp⟩
      | some b =>
        obtain ⟨after2,dvd2⟩ := spec2 b rfl
        have sum2 := Std.U64.checked_add_bv_spec os.size b
        cases e2 : Std.U64.checked_add os.size b with
        | none => exact ⟨none,_,by simp [core.option.Try.branch,core.option.FromResidual.from_residual,e,minus,minus',up2,e2]; rfl,by simp⟩
        | some z =>
          rw [e2] at sum2
          refine ⟨some (p,b),{os with align := core.cmp.impls.OrdU64.max os.align align, size := z},by simp [core.option.Try.branch,e,minus,minus',up2,e2],?_⟩
          rintro q c ⟨⟩
          exact ⟨after,by omega,sum2.2.1,dvd,more,keeps,dvd2,power⟩

/-- In the words of the claim: everything from `start` on goes up. -/
theorem Between.step {os os' : OutSec} {align size start p by_ : Nat} (h : Between os os' align size start p by_) {y : Packed} {need : Key → Need} {i : Nat}
    (moves : Key → Bool) (at_ : y.outs[i]? = some (os.size.val,os.align.val)) (up : ∀ k q, y.spot k = some (i,q) → moves k = true → start ≤ q)
    (down : ∀ k q, y.spot k = some (i,q) → moves k = false → q+(need k).size ≤ start ∨ (need k).size = 0) :
    Packed.Step need y {outs := y.outs.set i (os'.size.val,os'.align.val), spot := fun j => (y.spot j).map fun (o,q) => if o = i ∧ moves j = true then (o,q+by_) else (o,q)} :=
  .shift moves at_ up down (Nat.dvd_trans h.keeps h.moved) (Nat.le_of_eq h.grown.symm) h.keeps

/-- Then `k` has its place in between. -/
theorem Between.put {os os' : OutSec} {align size start p by_ : Nat} (h : Between os os' align size start p by_) {y : Packed} {need : Key → Need} {i : Nat} {moves : Key → Bool}
    (at_ : y.outs[i]? = some (os.size.val,os.align.val)) (inside : start ≤ os.size.val) (up : ∀ k q, y.spot k = some (i,q) → moves k = true → start ≤ q)
    (down : ∀ k q, y.spot k = some (i,q) → moves k = false → q+(need k).size ≤ start ∨ (need k).size = 0) {k : Key} (fits : (need k).size ≤ size) (aligned : (need k).align ∣ align) :
    let z : Packed := {outs := y.outs.set i (os'.size.val,os'.align.val), spot := fun j => (y.spot j).map fun (o,q) => if o = i ∧ moves j = true then (o,q+by_) else (o,q)}
    Packed.Step need z {z with spot := fun j => if j = k then some (i,p) else z.spot j} := by
  have := h.room
  have := h.grown
  refine .put (List.getElem?_set_self (List.getElem?_eq_some_iff.mp at_).1) (by omega) (Nat.dvd_trans aligned h.offset) (Nat.dvd_trans aligned h.align) fun j q _ hj full => ?_
  obtain ⟨⟨o,q'⟩,was,e⟩ := Option.map_eq_some_iff.mp hj
  dsimp only at e
  split at e <;> cases e
  · rename_i c
    have := up j q' was c.2
    exact .inr (by omega)
  · rename_i c
    have := (down j q was (by simpa using c)).resolve_right full
    have := h.from_
    exact .inl (by omega)

/-- In the words of the claim: `k` has its place there, and all else keeps its own. -/
theorem Behind.give {os os' : OutSec} {align size p : Nat} (h : Behind os os' align size p) {y : Packed} {need : Key → Need} {i : Nat}
    (at_ : y.outs[i]? = some (os.size.val,os.align.val)) {k : Key} (fits : (need k).size ≤ size) (aligned : (need k).align ∣ align) :
    Packed.Step need y {outs := y.outs.set i (os'.size.val,os'.align.val), spot := fun j => if j = k then some (i,p) else y.spot j} :=
  .give at_ h.after (by have := h.size; omega) (Nat.dvd_trans aligned h.offset) (Nat.dvd_trans aligned h.align) h.keeps

/-- In the words of the claim: all of section `s` is in `d` now. -/
theorem Behind.merge {os os' source : OutSec} {p : Nat} (h : Behind os os' source.align.val source.size.val p) {y : Packed} {need : Key → Need}
    {s d : Nat} {o : Nat × Nat} (ne : s ≠ d) (hs : y.outs[s]? = some (source.size.val,source.align.val)) (hd : y.outs[d]? = some (os.size.val,os.align.val)) :
    Packed.Step need y {outs := (y.outs.set d (os'.size.val,os'.align.val)).set s o, spot := fun j => (y.spot j).map fun (i,q) => if i = s then (d,p+q) else (i,q)} :=
  .merge ne hs hd h.after h.offset (Nat.le_of_eq h.size.symm) h.align h.keeps

#print axioms append_ok
#print axioms section_ok
#print axioms insert_ok
#print axioms Between.step
#print axioms Between.put
#print axioms Behind.give
#print axioms Behind.merge
end PeAppend
