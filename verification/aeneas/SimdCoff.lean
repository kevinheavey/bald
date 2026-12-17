import SimdCommon
open Aeneas Aeneas.Std Result ControlFlow Error
open Aeneas.Std.FearlessSimd callers Simd

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

namespace Coff

def delimiter (b : BitVec 8) : Bool :=
  [32#8,9#8,13#8,10#8,0#8,92#8,34#8].contains b

def special (b : Std.U8) := delimiter b.bv

theorem table : ∀ i : Fin 256, SPECIAL.val[i.val]? = some (delimiter (BitVec.ofNat 8 i.val)) := by
  simp only [SPECIAL, Array.make_val]
  decide +kernel

abbrev test := plain_len.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool

theorem check (c : Std.U8) : plain_len.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool.call_mut () c = ok (special c, ()) := by
  have ht := table ⟨c.bv.toNat, c.bv.isLt⟩
  have he : (core.convert.num.FromUsizeU8.from c).val = c.bv.toNat := by
    change (c.bv.setWidth System.Platform.numBits).toNat = _
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt]
    have h : c.bv.toNat < 256 := c.bv.isLt
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
  simp at ht
  simp [
    plain_len.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool.call_mut,
    Array.index_usize, lift, he, ht, special]

theorem rest (s : Slice Std.U8) (i : Std.Usize) (hi : i.val ≤ s.val.findIdx special) :
    ∃ n, (do
      let t ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
        s { start := i }
      let it ← core.slice.Slice.iter t
      let (o, _) ← core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position test it ()
      let d ← s.len - i
      let k ← lift (core.option.Option.unwrap_or o d)
      let j ← i + k
      ok (done j : ControlFlow Std.Usize Std.Usize)) = ok (done n) ∧ n.val = s.val.findIdx special := by
  have hb : s.val.findIdx special ≤ s.val.length := List.findIdx_le_length
  have hl : i.val ≤ s.val.length := by omega
  obtain ⟨o,it,hp,he⟩ := position test special check (s.drop i) 0#usize (by simp)
  obtain ⟨d,hd,hdv⟩ := minus s.len i (by simpa using hl)
  simp at hdv
  specialize he d (by simp [hdv])
  have hs := suffix special s.val i.val hi
  have hk : i.val + (core.option.Option.unwrap_or o d).val = s.val.findIdx special := by
    rw [he]
    simpa using hs
  obtain ⟨n,hn,hnv⟩ := Scan.plus i (core.option.Option.unwrap_or o d)
    (by rw [hk]; exact Nat.le_trans hb s.property)
  refine ⟨n, ?_, hnv.trans hk⟩
  have hp' : core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position test
      ⟨s.drop i,0⟩ () = ok (o,it) := by
    simp at hp
    exact hp
  simp only [Slice.index_SliceIndexRangeFromUsizeSliceInst,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index, Slice.length, ite_eq_left hl, bind_ok,
    core.slice.Slice.iter, hp', hd, lift]
  simp [hn]

def matchesByte (v : Bytes16) : Mask16 :=
  eitherMask
    (eitherMask (eitherMask (eq16 v 32#u8) (eq16 v 9#u8))
      (eitherMask (eq16 v 13#u8) (eq16 v 10#u8)))
    (eitherMask (eq16 v 0#u8) (eitherMask (eq16 v 92#u8) (eq16 v 34#u8)))

theorem run (s : Slice Std.U8) (i : Std.Usize)
    (hs : s.val.length + 16 ≤ Usize.max) (hi : i.val ≤ s.val.findIdx special) :
    ∃ n, plain_len_loop () s i = ok n ∧ n.val = s.val.findIdx special := by
  have hb : s.val.findIdx special ≤ s.val.length := List.findIdx_le_length
  unfold plain_len_loop
  rw [loop.eq_def, plain_len_loop.body]
  by_cases h : i.val + 16 ≤ s.val.length
  · obtain ⟨e,t,v,he,ht,hv,hb'⟩ := MaskProofs.load s i h
    have he' : e.val = i.val + 16 := by
      obtain ⟨j,hj,hjv⟩ := Scan.plus i 16#usize (by scalar_tac)
      rw [he] at hj
      simp at hj hjv
      exact hj ▸ hjv
    have hc : e ≤ s.len := by simp [he', h]
    have hm := Scan.locateBy special s i.val hi h (by decide) (matchesByte v) (by
      intro j
      simp [matchesByte, eitherMask, eq16, hb', special, delimiter, or_assoc])
    unfold Scan.part at ht
    unfold matchesByte at hm
    simp only [he, bind_ok, ite_eq_left hc, ht, hv, lift, bits16, bne_iff_ne]
    rcases hm with ⟨hz,hn⟩ | ⟨hz,hn⟩
    · simp only [hz, ne_eq, not_true_eq_false, ite_false, bind_ok]
      have hd : s.val.length - e.val < s.val.length - i.val := by omega
      exact run s e hs (by omega)
    · obtain ⟨j,hj,hjv⟩ := Scan.plus i (Scan.offset _) (by rw [hn]; omega)
      unfold Scan.offset at hj
      simp only [ite_eq_left hz, hj, bind_ok]
      exact ⟨j, rfl, hjv.trans hn⟩
  · obtain ⟨e,he,hev⟩ := Scan.plus i 16#usize (by scalar_tac)
    have hc : ¬ e ≤ s.len := by simp [hev, h]
    simp only [he, bind_ok, ite_eq_right hc]
    obtain ⟨n,hn,hv⟩ := rest s i hi
    rw [hn, bind_ok]
    exact ⟨n, rfl, hv⟩
termination_by s.val.length - i.val
decreasing_by exact hd

theorem plain (s : Slice Std.U8) (hs : s.val.length ≤ Isize.max.toNat) :
    ∃ n, plain_len () s = ok n ∧ n.val = s.val.findIdx special :=
  run s 0#usize (by have := room s hs; omega) (by simp)

#print axioms plain
end Coff
