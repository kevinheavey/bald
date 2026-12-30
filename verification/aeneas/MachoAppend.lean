import MachoSectionMerge
import Straight
import LoopInverse
import MachoLinkBaldAddresses

/-! `append` in `bald-macho-section-merge` gives an atom its place in an output section. Both ways in which Bald merges sections, one atom after the other or
with threads, change a section only with it. So the atoms of a section lie in order and apart, each aligned as its file asks. -/
open Aeneas Aeneas.Std Result bald_macho_section_merge
open LoopInverse (step got)
open MachoLink.Bald (Part Packed)
namespace MachoAppend
-- The overflow mode decides which form of a step applies.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

/-- An atom with its offset, as the section lists it. -/
def listed (x : Part) (p : bald_macho_ids.AtomId × Std.U64) : Prop := p.1.object.val = x.object ∧ p.1.section.val = x.index ∧ p.2.val = x.offset

/-- **What holds of a section while atoms are added**: it lists the atoms `l`, which are `Packed`. -/
structure Holds (s : bald_macho_core.OutSec) (l : List Part) : Prop where
  parts : List.Forall₂ listed l s.parts.val
  packed : Packed s.extent.size.val s.align_pow2.val l
  open_ : s.extent.private_tail.val = 0

/-- Going up to the next address with some remainder. -/
theorem reached {k m e : Nat} (small : k ≤ 64) (e_ : e < 2^64) : (e+(m+(2^64-e))%2^64%2^k)%2^k = m%2^k := by
  obtain ⟨c,c_⟩ := Nat.pow_dvd_pow 2 small
  rw [Nat.mod_mod_of_dvd _ ⟨c,c_⟩,Nat.add_mod,Nat.mod_mod,← Nat.add_mod,show e+(m+(2^64-e)) = m+2^k*c by omega,Nat.add_mul_mod_self_left]

/-- A new section has no atoms. -/
theorem Holds.none {s : bald_macho_core.OutSec} (empty : s.parts.val = []) (tail : s.extent.private_tail.val = 0) : Holds s [] :=
  ⟨by rw [empty]; exact .nil,.none,tail⟩

theorem pushed {α} {v w : alloc.vec.Vec α} {x : α} (run : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at run
  dsimp only at run
  split at run
  · rw [← got run]; simp
  · simp at run

/-- **Adding an atom.** It comes behind the others and gets its room. The section keeps its names. -/
theorem append_keeps {s s' : bald_macho_core.OutSec} {l : List Part} (h : Holds s l) {atom : bald_macho_ids.AtomId} {seat : Seat} {slot offset : Std.U64}
    (run : append s atom seat slot = ok (some offset,s')) :
    Holds s' (l ++ [⟨atom.object.val,atom.section.val,offset.val,slot.val,seat.modulus.val,seat.align_pow2.val⟩]) ∧ s.extent.size.val ≤ offset.val ∧ s'.extent.size.val = offset.val+slot.val ∧
      s'.segname = s.segname ∧ s'.sectname = s.sectname ∧ s'.zerofill = s.zerofill ∧ s'.flags = s.flags ||| (seat.flags &&& ATTRIBUTES) := by
  unfold append at run
  obtain ⟨e,e_,run⟩ := step run
  have e_ : e = s.extent.size := (got e_).symm
  subst e_
  simp only [lift,bind_ok] at run
  cases pow : U64.checked_shl 1#u64 seat.align_pow2 with
  | none => simp [pow,core.option.Try.branch,core.option.FromResidual.from_residual] at run
  | some one =>
  have shl := UScalar.checked_shl_spec 1#u64 seat.align_pow2
  rw [show UScalar.checked_shl 1#u64 seat.align_pow2 = some one from pow] at shl
  obtain ⟨small,_,one_⟩ := shl
  have small : seat.align_pow2.val < 64 := small
  have least : 2^seat.align_pow2.val < 2^64 := Nat.pow_lt_pow_right (by decide) small
  have one_ : one.val = 2^seat.align_pow2.val := by
    rw [one_]
    show 1*_%2^64 = _
    rw [Nat.one_mul,Nat.mod_eq_of_lt least]
  have some_ : 1 ≤ one.val := by rw [one_]; exact Nat.one_le_two_pow
  obtain ⟨mask,sub,wraps,m_⟩ := Straight.minus64 one 1#u64 some_
  have mask_ : mask.val = 2^seat.align_pow2.val-1 := by rw [m_,one_]; rfl
  simp only [pow,core.option.Try.branch,sub,wraps,bind_ok] at run
  cases sum : U64.checked_add s.extent.size (core.num.U64.wrapping_sub seat.modulus s.extent.size &&& mask) with
  | none => simp [sum,core.option.FromResidual.from_residual] at run
  | some o =>
  simp only [sum,bind_ok] at run
  cases stop : U64.checked_add o slot with
  | none => simp [stop,core.option.FromResidual.from_residual] at run
  | some z =>
  simp only [stop,bind_ok] at run
  obtain ⟨se,se_,run⟩ := step run
  obtain ⟨v,v_,run⟩ := step run
  obtain ⟨rfl,rfl⟩ : o = offset ∧ _ = s' := by simpa using run
  have bits : (core.num.U64.wrapping_sub seat.modulus s.extent.size &&& mask).val = (seat.modulus.val+(2^64-s.extent.size.val))%2^64%2^seat.align_pow2.val := by
    rw [UScalar.val_and,mask_,Nat.and_two_pow_sub_one_eq_mod]
    congr 1
    have := s.extent.size.hBounds
    rw [show core.num.U64.wrapping_sub seat.modulus s.extent.size = UScalar.wrapping_sub seat.modulus s.extent.size from rfl,UScalar.wrapping_sub_val_eq,
      show UScalar.size .U64 = 2^64 by simp [UScalar.size_def]]
  have plus := Std.U64.checked_add_bv_spec s.extent.size (core.num.U64.wrapping_sub seat.modulus s.extent.size &&& mask)
  rw [sum] at plus
  obtain ⟨_,o_,_⟩ := plus
  have more := Std.U64.checked_add_bv_spec o slot
  rw [stop] at more
  obtain ⟨_,z_,_⟩ := more
  have ends : se.size = z ∧ se.private_tail = 0#u64 := by
    have : (⟨z,0#u64⟩ : bald_macho_core.SectionExtent) = se := got se_
    subst this; exact ⟨rfl,rfl⟩
  have pushed := pushed v_
  have below := s.extent.size.hBounds
  have coarse : (core.cmp.impls.OrdU32.max s.align_pow2 seat.align_pow2).val = max s.align_pow2.val seat.align_pow2.val := by simp
  refine ⟨⟨?_,h.packed.add ?_ ?_ ?_ ?_ ?_,?_⟩,by omega,?_,rfl,rfl,rfl,rfl⟩
  · show List.Forall₂ listed _ v.val
    rw [pushed]
    exact List.rel_append h.parts (.cons ⟨rfl,rfl,rfl⟩ .nil)
  · show _ ≤ o.val; omega
  · show o.val+slot.val ≤ se.size.val
    rw [ends.1]; omega
  · show o.val%_ = _
    rw [o_,bits]
    exact reached (Nat.le_of_lt small) (by scalar_tac)
  · show seat.align_pow2.val ≤ (core.cmp.impls.OrdU32.max s.align_pow2 seat.align_pow2).val
    rw [coarse]; exact Nat.le_max_right ..
  · show s.align_pow2.val ≤ (core.cmp.impls.OrdU32.max s.align_pow2 seat.align_pow2).val
    rw [coarse]; exact Nat.le_max_left ..
  · show se.private_tail.val = 0
    rw [ends.2]; rfl
  · show se.size.val = _
    rw [ends.1]; exact z_

/-! ## An example: a section gets two atoms -/

/-- It succeeds if there is room. -/
theorem append_goes {s : bald_macho_core.OutSec} {atom : bald_macho_ids.AtomId} {seat : Seat} {slot : Std.U64} (small : seat.align_pow2.val < 64)
    (room : s.extent.size.val+2^seat.align_pow2.val+slot.val < 2^64) (few : s.parts.val.length < 100) : ∃ o s', append s atom seat slot = ok (some o,s') ∧
      o.val < s.extent.size.val+2^seat.align_pow2.val := by
  have least : 2^seat.align_pow2.val < 2^64 := Nat.pow_lt_pow_right (by decide) small
  have shl := UScalar.checked_shl_spec 1#u64 seat.align_pow2
  cases pow : U64.checked_shl 1#u64 seat.align_pow2 with
  | none => rw [show UScalar.checked_shl 1#u64 seat.align_pow2 = none from pow] at shl; exact absurd small (Nat.not_lt.mpr shl)
  | some one =>
  rw [show UScalar.checked_shl 1#u64 seat.align_pow2 = some one from pow] at shl
  have one_ : one.val = 2^seat.align_pow2.val := by
    rw [shl.2.2]
    show 1*_%2^64 = _
    rw [Nat.one_mul,Nat.mod_eq_of_lt least]
  obtain ⟨m,sub,wraps,m_⟩ := Straight.minus64 one 1#u64 (by rw [one_]; exact Nat.one_le_two_pow)
  have less : (core.num.U64.wrapping_sub seat.modulus s.extent.size &&& m).val < 2^seat.align_pow2.val := by
    rw [UScalar.val_and,m_,one_]
    show _ &&& (2^_-1) < _
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have plus := Std.U64.checked_add_bv_spec s.extent.size (core.num.U64.wrapping_sub seat.modulus s.extent.size &&& m)
  cases sum : U64.checked_add s.extent.size (core.num.U64.wrapping_sub seat.modulus s.extent.size &&& m) with
  | none => rw [sum] at plus; exact absurd plus (by scalar_tac)
  | some o =>
  rw [sum] at plus
  have more := Std.U64.checked_add_bv_spec o slot
  cases stop : U64.checked_add o slot with
  | none => rw [stop] at more; exact absurd more (by scalar_tac)
  | some z =>
  obtain ⟨v,push,_⟩ := Straight.result (alloc.vec.Vec.push_spec s.parts (atom,o) (by scalar_tac))
  unfold append
  simp only [bald_macho_core.SectionExtent.allocated,bind_ok,lift,pow,core.option.Try.branch,sub,wraps,sum,stop,core.convert.IntoFrom.into,
    bald_macho_core.SectionExtent.Insts.CoreConvertFromU64,bald_macho_core.SectionExtent.Insts.CoreConvertFromU64.from,push]
  exact ⟨_,_,rfl,by obtain ⟨_,o_,_⟩ := plus; omega⟩

/-- 5 bytes, and then 8 whose address leaves 4 when divided by 16. -/
theorem two_atoms : ∃ (s : bald_macho_core.OutSec) (x y : Part), Holds s [x,y] ∧ x.room = 5 ∧ y.room = 8 ∧ y.offset%16 = 4 := by
  let empty : bald_macho_core.OutSec := ⟨"__TEXT","__const",0#u32,0#u32,⟨0#u64,0#u64⟩,0#u64,0#u32,false,0#u32,0#u32,alloc.vec.Vec.new _⟩
  have h0 : Holds empty [] := .none (by simp [empty]) rfl
  obtain ⟨o1,s1,run1,less⟩ := append_goes (s := empty) (atom := ⟨0#u32,0#u32⟩) (seat := ⟨0#u64,0#u32,0#u32⟩) (slot := 5#u64) (by decide) (by decide) (by simp [empty])
  obtain ⟨h1,_,size1,_⟩ := append_keeps h0 run1
  have few1 : s1.parts.val.length = 1 := by have := h1.parts.length_eq; simpa using this.symm
  have zero : o1.val = 0 := by
    have less : o1.val < 0+2^0 := less
    omega
  obtain ⟨o2,s2,run2,_⟩ := append_goes (s := s1) (atom := ⟨0#u32,1#u32⟩) (seat := ⟨4#u64,4#u32,0#u32⟩) (slot := 8#u64) (by decide)
    (by rw [size1,zero]; decide) (by omega)
  obtain ⟨h2,_⟩ := append_keeps h1 run2
  exact ⟨s2,_,_,h2,rfl,rfl,h2.packed.seated _ (by simp)⟩

#print axioms append_keeps
#print axioms two_atoms
end MachoAppend
