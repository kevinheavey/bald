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
    ∃ e r os', source.extent = ok e ∧ os.append_section e = ok (r,os') ∧ ∀ p : Std.U64, r = some p → Behind os os' source.align.val source.size.val p.val := by
  obtain ⟨i,raw⟩ : ∃ i, source.raw_size = ok i := by unfold OutSec.raw_size; split <;> exact ⟨_,rfl⟩
  obtain ⟨j,raw'⟩ : ∃ i, os.raw_size = ok i := by unfold OutSec.raw_size; split <;> exact ⟨_,rfl⟩
  obtain ⟨r,os1,run,spec⟩ := append_ok os source.align source.size aligned h
  have start : source.extent = ok ⟨source.align,source.size,i,source.has_raw⟩ := by simp [OutSec.extent,raw]
  refine ⟨⟨source.align,source.size,i,source.has_raw⟩,?_⟩
  unfold OutSec.append_section
  simp only [raw',run,bind_ok]
  cases r with
  | none => exact ⟨none,os1,start,by simp [core.option.Try.branch,core.option.FromResidual.from_residual],by simp⟩
  | some p =>
    obtain ⟨good,_⟩ := spec p rfl
    by_cases zero : i = 0#u64
    · exact ⟨some p,{os1 with has_raw := os1.has_raw || source.has_raw, initialized_size := some (core.cmp.impls.OrdU64.max j 0#u64)},start,
        by simp [core.option.Try.branch,zero,lift],by rintro q ⟨⟩; exact ⟨good.after,good.size,good.offset,good.align,good.keeps,good.power⟩⟩
    · cases e : Std.U64.checked_add p i with
      | none => exact ⟨none,os1,start,by simp [core.option.Try.branch,core.option.FromResidual.from_residual,zero,e,lift],by simp⟩
      | some y =>
        exact ⟨some p,{os1 with has_raw := os1.has_raw || source.has_raw, initialized_size := some (core.cmp.impls.OrdU64.max j y)},start,
          by simp [core.option.Try.branch,zero,e,lift],
          by rintro q ⟨⟩; exact ⟨good.after,good.size,good.offset,good.align,good.keeps,good.power⟩⟩

/-- In the words of the claim: `k` has its place there, and all else keeps its own. -/
theorem Behind.give {os os' : OutSec} {align size p : Nat} (h : Behind os os' align size p) {y : Packed} {need : Key → Need} (sound : y.Sound need) {i : Nat}
    (at_ : y.outs[i]? = some (os.size.val,os.align.val)) {k : Key} (fits : (need k).size ≤ size) (aligned : (need k).align ∣ align) :
    ({outs := y.outs.set i (os'.size.val,os'.align.val), spot := fun j => if j = k then some (i,p) else y.spot j} : Packed).Sound need :=
  sound.give at_ h.after (by have := h.size; omega) (Nat.dvd_trans aligned h.offset) (Nat.dvd_trans aligned h.align) h.keeps

/-- In the words of the claim: all of section `s` is in `d` now. -/
theorem Behind.merge {os os' source : OutSec} {p : Nat} (h : Behind os os' source.align.val source.size.val p) {y : Packed} {need : Key → Need} (sound : y.Sound need)
    {s d : Nat} {o : Nat × Nat} (ne : s ≠ d) (hs : y.outs[s]? = some (source.size.val,source.align.val)) (hd : y.outs[d]? = some (os.size.val,os.align.val)) :
    ({outs := (y.outs.set d (os'.size.val,os'.align.val)).set s o, spot := fun j => (y.spot j).map fun (i,q) => if i = s then (d,p+q) else (i,q)} : Packed).Sound need :=
  sound.merge ne hs hd h.after h.offset (Nat.le_of_eq h.size.symm) h.align h.keeps

#print axioms append_ok
#print axioms section_ok
#print axioms Behind.give
#print axioms Behind.merge
end PeAppend
