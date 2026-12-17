import SimdCommon
open Aeneas Aeneas.Std Result ControlFlow Error
open Aeneas.Std.FearlessSimd callers Simd

namespace Merge

def WordAt (w : Std.U64) (a : Array Std.U8 16#usize) (base : Nat) : Prop :=
  ∀ j : Fin 8, some (w.bv.extractLsb' (8*j.val) 8) =
    (a.val[base + j.val]?).map U8.bv

theorem block (a : Array Std.U8 16#usize) :
    ∃ x y n, load_merge_hash_scan_16 () a = ok (x,y,n) ∧
      WordAt x a 0 ∧ WordAt y a 8 ∧ n.val = Scan.first a.to_slice := by
  obtain ⟨n,hn,hv⟩ := MaskProofs.merge a
  simp only [masks.merge, lift, bind_ok] at hn
  simp [load_merge_hash_scan_16, core.array.Array.index, core.ops.index.IndexSlice,
    core.slice.index.SliceIndexRangeToUsizeSlice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index,
    core.array.TryFromArrayCopySlice.try_from, core.result.Result.unwrap, lift, Slice.length]
  let x : Array Std.U8 8#usize := Array.from (a.val.take 8) (by simp)
  let y : Array Std.U8 8#usize := Array.from (a.val.drop 8) (by simp)
  refine ⟨core.num.U64.from_le_bytes x, core.num.U64.from_le_bytes y, n, ?_, ?_, ?_, hv⟩
  · simp [bytes16] at hn ⊢
    split at hn <;> simp_all [x,y]
  · intro j
    unfold core.num.U64.from_le_bytes
    rw [leByte _ _ _ (by simp)]
    simp [x]
    exact ⟨_, List.getElem?_eq_getElem (by simp; omega), rfl⟩
  · intro j
    unfold core.num.U64.from_le_bytes
    rw [leByte _ _ _ (by simp)]
    simp [y]
    exact ⟨_, List.getElem?_eq_getElem (by simp; omega), rfl⟩

#print axioms block
set_option maxHeartbeats 1200000

theorem word (a : Array Std.U8 16#usize) (i : Std.Usize) (h : i.val ≤ 8) :
    ∃ w, word_at a i = ok w := by
  obtain ⟨e,he,hev⟩ := Scan.plus i 8#usize (by scalar_tac)
  simp at hev
  simp [word_at, he, core.array.Array.index, core.ops.index.IndexSlice,
    core.slice.index.SliceIndexRangeUsizeSlice.index, core.array.TryFromArrayCopySlice.try_from,
    core.result.Result.unwrap, Slice.length, Array.to_slice, hev, List.slice_length,
    show i.val + 8 ≤ 16 by omega, show min (16 - i.val) 8 = 8 by omega]

theorem shift (x : Std.U64) : ∃ y, x <<< 8#i32 = ok y := by
  change ∃ y, UScalar.shiftLeft_IScalar x 8#i32 = ok y
  exact ⟨_, rfl⟩

theorem small (s : Slice Std.U8) (i : Std.Usize) (hi : i.val < s.val.length) :
    ∃ c, Slice.index_usize s i = ok c := by
  simp [Slice.index_usize, hi]

theorem tail (s : Slice Std.U8) : ∃ a b, merge_hash_tail s = ok (a,b) := by
  by_cases h : 16 ≤ s.val.length
  · let t : Array Std.U8 16#usize := Array.from (s.val.drop (s.val.length - 16)) (by simp; omega)
    have ht : core.slice.Slice.last_chunk 16#usize s = ok (some t) := by
      simp [core.slice.Slice.last_chunk, h, t]
    obtain ⟨a,ha⟩ := word t 0#usize (by simp)
    obtain ⟨b,hb⟩ := word t 8#usize (by simp)
    simp [merge_hash_tail, ht, ha, hb]
  by_cases h8 : 8 ≤ s.val.length
  · simp [merge_hash_tail, core.slice.Slice.last_chunk, core.slice.Slice.first_chunk,
      core.option.Option.unwrap, h, h8, lift]
  by_cases h4 : 4 ≤ s.val.length
  · simp [merge_hash_tail, core.slice.Slice.last_chunk, core.slice.Slice.first_chunk,
      core.option.Option.unwrap, h, h8, h4, lift]
  by_cases h0 : 0 < s.val.length
  · obtain ⟨j,hj,hv⟩ := minus s.len 1#usize (by simp; omega)
    obtain ⟨k,hk,hw⟩ := Simd.divide s.len 2#usize (by simp)
    simp at hv hw
    obtain ⟨a,ha⟩ := small s 0#usize (by simpa using h0)
    obtain ⟨b,hb⟩ := small s j (by omega)
    obtain ⟨c,hc⟩ := small s k (by omega)
    obtain ⟨d,hd⟩ := shift (UScalar.cast .U64 b)
    simp [merge_hash_tail, core.slice.Slice.last_chunk, h, h8, h4, h0, ha, hj, hb, hd, hk, hc, lift]
  simp [merge_hash_tail, core.slice.Slice.last_chunk, h, h8, h4, h0]

theorem mul (x y : Std.U64) : ∃ z, fold_mul x y = ok z := by
  have shr (a : Std.U128) : ∃ b, a >>> 64#i32 = ok b := by
    change ∃ b, UScalar.shiftRight_IScalar a 64#i32 = ok b
    exact ⟨_, rfl⟩
  obtain ⟨b,hb⟩ := shr (core.num.U128.wrapping_mul (UScalar.cast .U128 x) (UScalar.cast .U128 y))
  simp only [fold_mul, lift, bind_ok, hb]
  exact ⟨_, rfl⟩

theorem mix (u x y : Std.U64) : ∃ t, hash2_block u x y = ok t := by
  simp only [hash2_block, lift, bind_ok]
  exact mul _ _

theorem take (s : Slice Std.U8) (i : Std.Usize) (h : i.val ≤ s.val.length) :
    ∃ t, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
      s { «end» := i } = ok t ∧ t.val = s.val.take i.val := by
  simp [core.slice.index.SliceIndexRangeToUsizeSlice.index, Slice.length, h]

theorem fx (s : Slice Std.U8) (x y : Std.U64) :
    ∃ h, finish_merge_string_hash s x y = ok h := by
  obtain ⟨a,b,ht⟩ := tail s
  obtain ⟨c,hc⟩ := mul (x ^^^ a) (y ^^^ b)
  simp [finish_merge_string_hash, ht, lift, hc]

theorem secondary (s : Slice Std.U8) (n : Std.Usize) (x y : Std.U64)
    (h : s.val.length = n.val) : ∃ z, hash2_finish s n x y = ok z := by
  obtain ⟨t,ht,_⟩ := take s n (by omega)
  obtain ⟨a,b,hab⟩ := tail t
  by_cases hn : n ≤ 16#usize
  · obtain ⟨c,hc⟩ := mul (HASH2_SEED1 ^^^ a ^^^ HASH2_BLOCK) (HASH2_SEED2 ^^^ b ^^^ HASH2_WORD)
    simp only [hash2_finish, ht, bind_ok, hab, ite_eq_left hn, lift]
    simp [hc]
    exact mul _ _
  · obtain ⟨c,hc⟩ := mul (x ^^^ a ^^^ HASH2_BLOCK) (y ^^^ b ^^^ HASH2_WORD)
    simp only [hash2_finish, ht, bind_ok, hab, ite_eq_right hn, lift]
    simp [hc]
    exact mul _ _

abbrev finish :=
  scan_merge_string_hash.closure.Insts.CoreOpsFunctionFnTupleUsizeU64U64U64U64ScanResult.call

def Hashes (h2 : Bool) (s : Slice Std.U8) (n : Std.Usize) (x y u v a b : Std.U64) :=
  ∃ t : Slice Std.U8, t.val = s.val.take n.val ∧
    finish_merge_string_hash t x y = ok a ∧
    (if h2 then hash2_finish t n u v = ok b else b = 0#u64)

theorem finishSpec (h2 : Bool) (s : Slice Std.U8) (n : Std.Usize) (x y u v : Std.U64)
    (h : n.val ≤ s.val.length) :
    ∃ a b, finish (s,h2) (n,x,y,u,v) = ok (n,a,b) ∧ Hashes h2 s n x y u v a b := by
  obtain ⟨t,ht,htv⟩ := take s n h
  obtain ⟨a,ha⟩ := fx t x y
  obtain ⟨b,hb⟩ := secondary t n u v (by rw [htv,List.length_take,Nat.min_eq_left h])
  simp only [Slice.index_SliceIndexRangeToUsizeSliceInst] at ht
  cases h2
  · refine ⟨a,0#u64,?_,t,htv,ha,rfl⟩
    simp [finish, scan_merge_string_hash.closure.Insts.CoreOpsFunctionFnTupleUsizeU64U64U64U64ScanResult.call,
      ht, ha]
  · refine ⟨a,b,?_,t,htv,ha,hb⟩
    simp [finish, scan_merge_string_hash.closure.Insts.CoreOpsFunctionFnTupleUsizeU64U64U64U64ScanResult.call,
      ht, ha, hb]


def Chunk (s : Slice Std.U8) (pos : Nat) (a : Array Std.U8 16#usize) :=
  a.val = s.val.slice pos (pos+16)

theorem window (s : Slice Std.U8) (i e : Std.Usize)
    (he : e.val = i.val + 16) (hl : e.val ≤ s.val.length) :
    ∃ t a x y z, Scan.part s i e = ok t ∧
      core.array.TryFromSharedArraySlice.try_from 16#usize t = ok (.Ok a) ∧
      load_merge_hash_scan_16 () a = ok (x,y,z) ∧ Chunk s i.val a ∧
      WordAt x a 0 ∧ WordAt y a 8 ∧ z.val = Scan.first a.to_slice := by
  obtain ⟨t,ht,hv⟩ := Scan.sub s i e (by omega) hl
  have hn : t.val.length = 16 := by rw [hv, List.slice_length]; omega
  let a : Array Std.U8 16#usize := Array.from t.val (by simp [hn])
  obtain ⟨x,y,z,hb,hx,hy,hz⟩ := block a
  refine ⟨t,a,x,y,z,ht,?_,hb,?_,hx,hy,hz⟩
  · simp [core.array.TryFromSharedArraySlice.try_from, show t.len = 16#usize from UScalar.eq_of_val_eq (by simp [hn]), a]
  · simp [Chunk, a, hv, he]

theorem whereZero (s : Slice Std.U8) (i : Nat) (a : Array Std.U8 16#usize)
    (z : Std.Usize) (hc : Chunk s i a) (hz : z.val = Scan.first a.to_slice)
    (hi : i ≤ Scan.first s) (he : i+16 ≤ s.val.length) :
    (z = 16#usize ∧ i+16 ≤ Scan.first s) ∨
    (z ≠ 16#usize ∧ i+z.val = Scan.first s ∧ z.val < 16) := by
  have ha : a.to_slice.val.length = 16 := by simp
  have hb := Scan.bound a.to_slice
  have get (j : Nat) (hj : j < 16) :
      a.to_slice.val[j]'(by omega) = s.val[i+j]'(by omega) := by
    unfold Chunk at hc
    simp [hc, List.getElem_slice i (i+16) j s.val (by omega)]
  have low : i+z.val ≤ Scan.first s := by
    by_contra! h
    have hv := Scan.miss a.to_slice (show Scan.first s - i < Scan.first a.to_slice by omega)
    rw [get _ (by omega)] at hv
    exact hv (by simp [show i+(Scan.first s-i) = Scan.first s by omega, Scan.hit s (by omega)])
  by_cases eq : z = 16#usize
  · left
    exact ⟨eq, by simp [eq] at low; exact low⟩
  · have hlt : z.val < 16 := by
      by_contra! h
      exact eq (UScalar.eq_of_val_eq (by simp; omega))
    have hv := Scan.hit a.to_slice (by omega)
    rw [get _ (by omega)] at hv
    right
    refine ⟨eq,?_,hlt⟩
    rw [hz] at low ⊢
    exact Nat.le_antisymm low (Nat.le_of_not_gt (fun h => Scan.miss s h hv))

theorem scalarNul (s : Slice Std.U8) (i : Std.Usize) (hi : i.val ≤ Scan.first s)
    (hn : Scan.first s < s.val.length) :
    ∃ j, NulStrings.first_nul_from s i = ok j ∧ j.val = Scan.first s := by
  let f := NulStrings.first_nul_from.closure.Insts.CoreOpsFunctionFnMutTupleShared0U8Bool
  let p : Std.U8 → Bool := (· == 0#u8)
  have hf (x : Std.U8) : f.call_mut () x = ok (p x, ()) := by
    simp [f,
      NulStrings.first_nul_from.closure.Insts.CoreOpsFunctionFnMutTupleShared0U8Bool.call_mut, p]
    apply Bool.eq_iff_iff.mpr; simp
  obtain ⟨o,it,hp,he⟩ := position f p hf (s.drop i) 0#usize (by simp)
  have hp' : core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position f
      ⟨s.drop i,0⟩ () = ok (o,it) := by simp at hp; exact hp
  have hs := suffix p s.val i.val hi
  specialize he (s.drop i).len (by simp)
  have ho : i.val + (core.option.Option.unwrap_or o (s.drop i).len).val = Scan.first s := by
    rw [he]
    simpa [Scan.first, p] using hs
  cases o with
  | none =>
    simp [core.option.Option.unwrap_or] at ho
    omega
  | some k =>
    change i.val + k.val = Scan.first s at ho
    obtain ⟨j,hj,hv⟩ := Scan.plus i k (by rw [ho]; exact Nat.le_trans (Scan.bound s) s.property)
    refine ⟨j,?_,hv.trans ho⟩
    unfold f at hp'
    simp [NulStrings.first_nul_from, core.slice.index.SliceIndexRangeFromUsizeSlice.index,
      Slice.length, show i.val ≤ s.val.length by omega, core.slice.Slice.iter, hp',
      core.option.Option.expect, hj]

/-- A sequential transcript of the complete 16-byte rounds. The first
hash alternates accumulators. The optional second hash does the same,
with a different mixing function. -/
inductive Rounds (h2 : Bool) (s : Slice Std.U8) :
    Nat → Std.U64 → Std.U64 → Std.U64 → Std.U64 → Prop where
  | init : Rounds h2 s 0 FX_MERGE_SEED1 FX_MERGE_SEED2 HASH2_SEED1 HASH2_SEED2
  | next {pos x y u v a w0 w1 t u' v'}
      (prev : Rounds h2 s pos x y u v)
      (block : Chunk s pos a) (lo : WordAt w0 a 0) (hi : WordAt w1 a 8)
      (fx : fold_mul (x ^^^ w0) (FX_MERGE_ZERO_GUARD ^^^ w1) = ok t)
      (other : if h2 then u' = v ∧ hash2_block u w0 w1 = ok v' else u' = u ∧ v' = v) :
      Rounds h2 s (pos+16) y t u' v'

def Good (h2 : Bool) (s : Slice Std.U8) (r : Result ScanResult) :=
  ∃ n a b, r = ok (n,a,b) ∧ n.val = Scan.first s + 1 ∧
    ∃ pos x y u v, Rounds h2 s pos x y u v ∧ pos ≤ Scan.first s ∧
      Scan.first s < pos+16 ∧ Hashes h2 s n x y u v a b

theorem doneAt {h2 : Bool} {s : Slice Std.U8} {pos : Nat} {x y u v : Std.U64}
    (hr : Rounds h2 s pos x y u v) (hn : Scan.first s < s.val.length)
    (hi : pos ≤ Scan.first s) (hx : Scan.first s < pos+16)
    (j : Std.Usize) (hj : j.val = Scan.first s) :
    ∃ n ans, j + 1#usize = ok n ∧ finish (s,h2) (n,x,y,u,v) = ok ans ∧ Good h2 s (ok ans) := by
  obtain ⟨n,he,hv⟩ := Scan.plus j 1#usize (by have := s.property; simp; omega)
  simp at hv
  obtain ⟨a,b,hf,good⟩ := finishSpec h2 s n x y u v (by omega)
  exact ⟨n,_,he,hf,n,a,b,rfl,by omega,pos,x,y,u,v,hr,hi,hx,good⟩


set_option maxHeartbeats 2400000

theorem single (h2 : Bool) (s : Slice Std.U8) (i : Std.Usize) (x y u v : Std.U64)
    (hs : s.val.length + 32 ≤ Usize.max) (hn : Scan.first s < s.val.length)
    (hi : i.val ≤ Scan.first s) (hr : Rounds h2 s i.val x y u v) :
    Good h2 s (scan_merge_string_hash_loop0_loop0 h2 () s s x y u v i) := by
  obtain ⟨e,he,hev⟩ := Scan.plus i 16#usize (by simp; omega)
  simp at hev
  unfold scan_merge_string_hash_loop0_loop0
  rw [loop.eq_def]
  dsimp only
  rw [scan_merge_string_hash_loop0_loop0.body, he, bind_ok]
  by_cases hl : e.val ≤ s.val.length
  · obtain ⟨t,a,w0,w1,z,ht,ha,hload,hchunk,hlo,hhi,hz⟩ := window s i e hev hl
    unfold Scan.part at ht
    have hc : e ≤ s.len := by simpa [UScalar.le_equiv] using hl
    simp only [bind_ok, ite_eq_left hc, ht, ha, core.result.Result.unwrap, hload, bne_iff_ne]
    rcases whereZero s i.val a z hchunk hz hi (by omega) with ⟨hz16,hnxt⟩ | ⟨hne,heq,hlt⟩
    · obtain ⟨q,hq⟩ := mul (x ^^^ w0) (FX_MERGE_ZERO_GUARD ^^^ w1)
      obtain ⟨r,hmix⟩ := mix u w0 w1
      have hd : s.val.length - e.val < s.val.length - i.val := by omega
      cases h2
      · simp [hz16,hq,lift]
        exact single false s e y q u v hs hn (by omega)
          (by rw [hev]; exact Rounds.next hr hchunk hlo hhi hq (by simp))
      · simp [hz16,hq,lift,hmix]
        exact single true s e y q v r hs hn (by omega)
          (by rw [hev]; exact Rounds.next hr hchunk hlo hhi hq (by simp [hmix]))
    · obtain ⟨j,hj,hjv⟩ := Scan.plus i z (by rw [heq]; omega)
      obtain ⟨n,ans,hadd,hfin,hgood⟩ := doneAt hr hn hi (by omega) j (hjv.trans heq)
      unfold finish at hfin
      simp [show z.val ≠ 16 by omega, hj, hadd, hfin]
      exact hgood
  · obtain ⟨j,hj,hjv⟩ := scalarNul s i hi hn
    obtain ⟨n,ans,hadd,hfin,hgood⟩ := doneAt hr hn hi (by omega) j hjv
    unfold finish at hfin
    simp [hl,hj,hadd,hfin]
    exact hgood
termination_by s.val.length - i.val
decreasing_by all_goals exact hd

theorem dual (h2 : Bool) (s : Slice Std.U8) (i : Std.Usize) (x y u v : Std.U64)
    (hs : s.val.length + 32 ≤ Usize.max) (hn : Scan.first s < s.val.length)
    (hi : i.val ≤ Scan.first s) (hr : Rounds h2 s i.val x y u v) :
    Good h2 s (scan_merge_string_hash_loop0 h2 () s s x y u v i) := by
  obtain ⟨e,he,hev⟩ := Scan.plus i 32#usize (by simp; omega)
  simp at hev
  unfold scan_merge_string_hash_loop0
  rw [loop.eq_def]
  dsimp only
  rw [scan_merge_string_hash_loop0.body, he, bind_ok]
  by_cases hl : e.val ≤ s.val.length
  · obtain ⟨m,hm,hmv⟩ := Scan.plus i 16#usize (by simp; omega)
    simp at hmv
    obtain ⟨t,a,w0,w1,z,ht,ha,hload,hchunk,hlo,hhi,hz⟩ := window s i m hmv (by omega)
    obtain ⟨t',b,w2,w3,z',ht',hb,hload',hchunk',hlo',hhi',hz'⟩ := window s m e (by omega) hl
    unfold Scan.part at ht ht'
    have hc : e ≤ s.len := by simpa [UScalar.le_equiv] using hl
    simp only [bind_ok, ite_eq_left hc, hm, ht, ha, core.result.Result.unwrap, hload,
      ht', hb, hload', bne_iff_ne]
    rcases whereZero s i.val a z hchunk hz hi (by omega) with ⟨hz16,hnxt⟩ | ⟨hne,heq,hlt⟩
    · obtain ⟨q,hq⟩ := mul (x ^^^ w0) (FX_MERGE_ZERO_GUARD ^^^ w1)
      obtain ⟨r,hmix⟩ := mix u w0 w1
      have hr1 : Rounds h2 s m.val y q (if h2 then v else u) (if h2 then r else v) := by
        rw [hmv]
        exact Rounds.next hr hchunk hlo hhi hq (by cases h2 <;> simp [hmix])
      rcases whereZero s m.val b z' hchunk' hz' (by omega) (by omega) with
        ⟨hz16',hnxt'⟩ | ⟨hne',heq',hlt'⟩
      · obtain ⟨q',hq'⟩ := mul (y ^^^ w2) (FX_MERGE_ZERO_GUARD ^^^ w3)
        obtain ⟨r',hmix'⟩ := mix v w2 w3
        have hd : s.val.length - e.val < s.val.length - i.val := by omega
        have he' : e.val = m.val + 16 := by omega
        cases h2
        · simp [hz16,hz16',hq,hq',lift]
          exact dual false s e q q' u v hs hn (by omega)
            (by rw [he']; exact Rounds.next hr1 hchunk' hlo' hhi' hq' (by simp))
        · simp [hz16,hz16',hq,hq',lift,hmix,hmix']
          exact dual true s e q q' r r' hs hn (by omega)
            (by rw [he']; exact Rounds.next hr1 hchunk' hlo' hhi' hq' (by simp [hmix']))
      · obtain ⟨rel,hrel,hrelv⟩ := Scan.plus 16#usize z' (by simp; omega)
        simp at hrelv
        obtain ⟨j,hj,hjv⟩ := Scan.plus i rel (by omega)
        obtain ⟨n,ans,hadd,hfin,hgood⟩ := doneAt hr1 hn (by omega) (by omega) j (by omega)
        unfold finish at hfin
        have hlt : z'.val ≠ 16 := by omega
        cases h2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hfin
        · simp [hz16,hlt,hq,lift,hrel,hj,hadd,hfin]
          exact hgood
        · simp [hz16,hlt,hq,lift,hmix,hrel,hj,hadd,hfin]
          exact hgood
    · obtain ⟨j,hj,hjv⟩ := Scan.plus i z (by rw [heq]; omega)
      obtain ⟨n,ans,hadd,hfin,hgood⟩ := doneAt hr hn hi (by omega) j (hjv.trans heq)
      unfold finish at hfin
      simp [show z.val ≠ 16 by omega, hj, hadd, hfin]
      exact hgood
  · obtain ⟨n,a,b,hsuc,rest⟩ := single h2 s i x y u v hs hn hi hr
    simp [hl,hsuc]
    exact ⟨n,a,b,rfl,rest⟩
termination_by s.val.length - i.val
decreasing_by all_goals exact hd

theorem scan (h2 : Bool) (s : Slice Std.U8) (hs : s.val.length ≤ Isize.max.toNat)
    (hn : Scan.first s < s.val.length) : Good h2 s (scan_merge_string_hash h2 () s) := by
  rw [scan_merge_string_hash, NulStrings.bytes, bind_ok]
  exact dual h2 s 0#usize _ _ _ _ (room s hs) hn (by simp)
    (by simpa using Rounds.init (h2:=h2) (s:=s))

#print axioms scan
end Merge
