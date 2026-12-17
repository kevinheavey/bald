import Masks
import SimdScan

open Aeneas Aeneas.Std Result ControlFlow Error
open Aeneas.Std.FearlessSimd

namespace MaskProofs

theorem load (s : Slice Std.U8) (i : Std.Usize) (h : i.val + 16 ≤ s.val.length) :
    ∃ e t v, i + 16#usize = ok e ∧ Scan.part s i e = ok t ∧ bytes16 () t = ok v ∧
      ∀ j : Fin 16, v j = (s.val[i.val+j.val]'(by omega)).bv := by
  obtain ⟨e,he,hw⟩ := Scan.plus i 16#usize (by have := s.property; scalar_tac)
  simp at hw
  obtain ⟨t,ht,hs⟩ := Scan.sub s i e (by omega) (by omega)
  have hl : t.val.length = 16 := by rw [hs, List.slice_length]; omega
  refine ⟨e, t, fun j => (t.val[j.val]'(by rw [hl]; exact j.isLt)).bv, he, ht, ?_, ?_⟩
  · unfold bytes16
    rw [dite_eq_left hl]
  · intro j
    simp [hs, List.getElem_slice i.val e.val j.val s.val (by omega)]

def MaskSpec (r : Result Std.U64) (p : Fin 16 → Bool) :=
  ∃ m, r = ok m ∧ ∀ j : Fin 16, m.bv.getLsbD j.val = p j

theorem bits (v : Mask16) (j : Fin 16) : (bits16 v).bv.getLsbD j.val = v j := by
  rw [bits16, Scan.lane _ _ (by omega), dite_eq_left j.isLt]

theorem directives (s : Slice Std.U8) (i : Std.Usize) (h : i.val + 16 ≤ s.val.length) :
    MaskSpec (masks.coff () s i) (fun j =>
      let b := (s.val[i.val+j.val]'(by omega)).bv
      [32#8,9#8,13#8,10#8,0#8,92#8,34#8].contains b) := by
  obtain ⟨e,t,v,he,ht,hv,hb⟩ := load s i h
  unfold Scan.part at ht
  simp only [MaskSpec, masks.coff, he, ht, hv, bind_ok, lift]
  refine ⟨_, rfl, ?_⟩
  intro j
  rw [bits]
  apply Bool.eq_iff_iff.mpr
  simp [eitherMask, eq16, hb, or_assoc]

theorem archive32 (s : Slice Std.U8) (i : Std.Usize) (h : i.val + 16 ≤ s.val.length)
    (x : Std.U32) :
    MaskSpec (masks.archive32 () s i x) (fun j =>
      (s.val[i.val+j.val]'(by omega)).bv == x.bv.extractLsb' (8 * (j.val % 4)) 8) := by
  obtain ⟨e,t,v,he,ht,hv,hb⟩ := load s i h
  unfold Scan.part at ht
  simp only [MaskSpec, masks.archive32, he, ht, hv, bind_ok, lift]
  refine ⟨_, rfl, ?_⟩
  intro j
  rw [bits, equalBytes, hb]
  rfl

theorem archive64 (s : Slice Std.U8) (i : Std.Usize) (h : i.val + 16 ≤ s.val.length)
    (x : Std.U64) :
    MaskSpec (masks.archive64 () s i x) (fun j =>
      (s.val[i.val+j.val]'(by omega)).bv == x.bv.extractLsb' (8 * (j.val % 8)) 8) := by
  obtain ⟨e,t,v,he,ht,hv,hb⟩ := load s i h
  unfold Scan.part at ht
  simp only [MaskSpec, masks.archive64, he, ht, hv, bind_ok, lift]
  refine ⟨_, rfl, ?_⟩
  intro j
  rw [bits, equalBytes, hb]
  rfl

theorem merge (a : Array Std.U8 16#usize) :
    Scan.Correct a.to_slice (masks.merge () a) := by
  let s := a.to_slice
  have hl : s.val.length = 16 := by simp [s, Array.to_slice]
  let v : Bytes16 := fun j => (s.val[j.val]'(by rw [hl]; exact j.isLt)).bv
  have hv : bytes16 () s = ok v := by unfold bytes16; rw [dite_eq_left hl]
  have hm := Scan.locate s 0 (by omega) (by omega) (by decide) (eq16 v 0#u8)
    (by
      intro j
      simp [eq16, v]
      constructor
      · intro h; exact UScalar.eq_of_val_eq (congrArg BitVec.toNat h)
      · intro h; simp [h])
  change Scan.Correct s _
  unfold s at hv
  simp only [masks.merge, lift, bind_ok, hv, bits16]
  rcases hm with ⟨hz,hn⟩ | ⟨hz,hn⟩
  · rw [ite_eq_left hz]
    refine ⟨_, rfl, ?_⟩
    have := Scan.bound s
    simp
    omega
  · rw [ite_eq_right hz]
    exact ⟨_, rfl, by simpa [Scan.offset] using hn⟩

#print axioms directives
#print axioms archive32
#print axioms archive64
#print axioms merge
end MaskProofs
