import SimdMerge

/-! Compare the fused scanner against the separately extracted standalone
hashes. Rounds records the complete blocks before the first NUL. Each
reference consumes the same blocks but tracks its position differently. -/
open Aeneas Aeneas.Std Result ControlFlow Error
open callers Simd
namespace Merge

set_option maxHeartbeats 2200000

theorem decode {w : Std.U64} {a : Array Std.U8 16#usize} {base : Nat}
    (hw : WordAt w a base) (b : Array Std.U8 8#usize)
    (hb : b.val = (a.val.drop base).take 8) : w = core.num.U64.from_le_bytes b := by
  apply UScalar.eq_of_val_eq
  apply BitVec.toNat_inj.mpr
  apply BitVec.eq_of_getElem_eq
  intro i hi
  change i < 64 at hi
  let j : Fin 8 := ⟨i / 8, by omega⟩
  have he : (BitVec.extractLsb' (j.val * 8) 8 w.bv) =
      (core.num.U64.from_le_bytes b).bv.extractLsb' (8 * j.val) 8 := by
    rw [Nat.mul_comm]
    unfold core.num.U64.from_le_bytes
    rw [leByte _ _ j.val (by simp)]
    apply Option.some.inj
    rw [hw j]
    simp [hb]
    exact ⟨_, List.getElem?_eq_getElem (by simp; have := b.property; simp [hb] at this; omega), rfl⟩
  have hbit := congrArg (fun v : BitVec 8 => v.getLsbD (i % 8)) he
  simp only [BitVec.getLsbD_extractLsb', Nat.mul_comm j.val 8,
    show 8*j.val+i%8 = i by dsimp [j]; omega, show i%8 < 8 by omega, decide_true, Bool.true_and] at hbit
  exact hbit

theorem read {w : Std.U64} {a : Array Std.U8 16#usize} {base : Nat}
    (hw : WordAt w a base) (s : Slice Std.U8) (i : Std.Usize)
    (hi : i.val + 8 ≤ s.val.length)
    (he : (s.val.drop i.val).take 8 = (a.val.drop base).take 8) :
    read_word s i = ok w := by
  obtain ⟨e,hadd,hev⟩ := Scan.plus i 8#usize (by have := s.property; simp; omega)
  simp at hev
  let b : Array Std.U8 8#usize := Array.from ((s.val.drop i.val).take 8) (by simp; omega)
  rw [decode hw b (by simp [b,he])]
  simp [read_word, hadd, core.slice.index.SliceIndexRangeUsizeSlice.index, hev, hi,
    core.array.TryFromArrayCopySlice.try_from, core.result.Result.unwrap, Slice.length,
    List.slice, show min 8 (s.val.length - i.val) = 8 by omega, b]

theorem sameMix : multiply_mix = fold_mul := by rfl
theorem sameSeed1 : SEED1 = FX_MERGE_SEED1 := by rw [SEED1, FX_MERGE_SEED1]
theorem sameSeed2 : SEED2 = FX_MERGE_SEED2 := by rw [SEED2, FX_MERGE_SEED2]
theorem sameGuard : PREVENT_TRIVIAL_ZERO_COLLAPSE = FX_MERGE_ZERO_GUARD := by
  rw [PREVENT_TRIVIAL_ZERO_COLLAPSE, FX_MERGE_ZERO_GUARD]

/-- The standalone second hash advances an index into the entire
NUL-terminated prefix. At least one byte must remain after each block. -/
theorem secondRounds {s : Slice Std.U8} {pos : Nat} {x y u v : Std.U64}
    (hr : Rounds true s pos x y u v) (t : Slice Std.U8)
    (ht : t.val = s.val.take t.val.length) (h : pos < t.val.length) :
    ∃ i : Std.Usize, i.val = pos ∧
      merge_hash2_loop t HASH2_SEED1 HASH2_SEED2 0#usize = merge_hash2_loop t u v i := by
  induction hr with
  | init => exact ⟨0#usize, by simp, rfl⟩
  | @next p x y u v a w0 w1 q u' v' prev hc hlo hhi _ other ih =>
    simp only [↓reduceIte] at other
    obtain ⟨rfl,hmix⟩ := other
    obtain ⟨i,hi,ih⟩ := ih (by omega)
    have limit := t.property
    obtain ⟨j,hj,hjv⟩ := Scan.plus i 8#usize (by simp; omega)
    obtain ⟨e,he,hev⟩ := Scan.plus i 16#usize (by simp; omega)
    obtain ⟨d,hd,hdv⟩ := minus t.len i (by simp; omega)
    simp at hjv hev hdv
    unfold Chunk at hc
    have h0 := read hlo t i (by omega) (by
      rw [ht, hc]
      simp [List.slice, List.drop_take, List.take_take, hi, show min 8 (t.val.length - p) = 8 by omega])
    have h1 := read hhi t j (by omega) (by
      rw [ht, hc]
      simp [List.slice, List.drop_take, List.take_take, List.drop_drop, hi, hjv,
        show min 8 (t.val.length - (p+8)) = 8 by omega])
    refine ⟨e, by omega, ih.trans ?_⟩
    unfold merge_hash2_loop
    rw [loop.eq_def]
    dsimp only
    rw [merge_hash2_loop.body]
    simp [hd, show 16 < d.val by omega, h0, hj, h1, hmix, he]

theorem secondHash {s : Slice Std.U8} {pos : Nat} {x y u v : Std.U64}
    (hr : Rounds true s pos x y u v) (t : Slice Std.U8)
    (ht : t.val = s.val.take t.val.length) (h : pos < t.val.length)
    (he : t.val.length ≤ pos+16) :
    merge_hash2 t = hash2_finish t t.len u v := by
  obtain ⟨i,hi,hloop⟩ := secondRounds hr t ht h
  obtain ⟨d,hd,hdv⟩ := minus t.len i (by simp; omega)
  simp at hdv
  rw [merge_hash2, hloop, merge_hash2_loop, loop.eq_def]
  dsimp only
  rw [merge_hash2_loop.body]
  simp [hd, show ¬16 < d.val by omega]

/-- FxHasher iterates over a shrinking slice that excludes the final
byte. Relate its remaining slice to the scanner's absolute position. -/
theorem firstRounds {h2 : Bool} {s : Slice Std.U8} {pos : Nat} {x y u v : Std.U64}
    (hr : Rounds h2 s pos x y u v) (t : Slice Std.U8)
    (ht : t.val = s.val.take t.val.length) (h : pos ≤ t.val.length) :
    ∃ rest : Slice Std.U8, rest.val = t.val.drop pos ∧
      hash_bytes_loop t SEED1 SEED2 = hash_bytes_loop rest x y := by
  induction hr with
  | init => exact ⟨t, by simp, by rw [sameSeed1, sameSeed2]⟩
  | @next p x y u v a w0 w1 q u' v' prev hc hlo hhi hmix _ ih =>
    obtain ⟨r,hr,ih⟩ := ih (by omega)
    have hl : 16 ≤ r.val.length := by rw [hr, List.length_drop]; omega
    have hsplit : core.slice.Slice.split_first_chunk 16#usize r = ok (some (a, r.drop 16#usize)) := by
      simp [core.slice.Slice.split_first_chunk, hl]
      apply Std.Array.ext
      simp
      unfold Chunk at hc
      rw [hr, ht, hc]
      simp [List.slice, List.drop_take, List.take_take, show min 16 (t.val.length-p) = 16 by omega]
    let lo : Array Std.U8 8#usize := Array.from (a.val.take 8) (by simp)
    let hi : Array Std.U8 8#usize := Array.from (a.val.drop 8) (by simp)
    rw [decode hlo lo (by simp [lo]), decode hhi hi (by simp [hi, List.take_of_length_le])] at hmix
    refine ⟨r.drop 16#usize, by simp [hr, List.drop_drop], ih.trans ?_⟩
    unfold hash_bytes_loop
    rw [loop.eq_def]
    dsimp only
    rw [hash_bytes_loop.body]
    simp [hsplit, core.array.Array.index, core.ops.index.IndexSlice,
      core.slice.index.SliceIndexRangeToUsizeSlice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index,
      core.array.TryFromArrayCopySlice.try_from, core.result.Result.unwrap, lift, Slice.length, sameMix, sameGuard]
    simp [lo, hi] at hmix
    rw [hmix, bind_ok]

theorem firstHash {h2 : Bool} {s : Slice Std.U8} {pos : Nat} {x y u v : Std.U64}
    (hr : Rounds h2 s pos x y u v) (t : Slice Std.U8)
    (ht : t.val = s.val.take t.val.length) (h : pos ≤ t.val.length)
    (he : t.val.length < pos+16) : hash_bytes_loop t SEED1 SEED2 = ok (x,y) := by
  obtain ⟨r,hr,hloop⟩ := firstRounds hr t ht h
  have hl : ¬16 ≤ r.val.length := by rw [hr, List.length_drop]; omega
  rw [hloop, hash_bytes_loop, loop.eq_def]
  dsimp only
  rw [hash_bytes_loop.body]
  simp [core.slice.Slice.split_first_chunk, hl]

def finish64 (z : Std.U64) : Std.U64 :=
  core.num.U64.rotate_left (core.num.U64.wrapping_mul z FX_MERGE_K) 26#u32

/-- The scalar hasher stores a usize, while Bald specializes to u64. -/
theorem finishCast (bits : System.Platform.numBits = 64) (z : Std.U64) :
    (do let h ← FxHasher.default
        let h' ← FxHasher.write_u64 h z
        FxHasher.finish h') = ok (finish64 z) := by
  simp only [FxHasher.default, FxHasher.write_u64, FxHasher.add_to_hash, FxHasher.finish,
    FxHasher.finish.ROTATE, lift, bind_ok, finish64, K, FX_MERGE_K]
  congr 1
  apply UScalar.eq_of_val_eq
  simp only [core.num.Usize.rotate_left, core.num.U64.rotate_left, UScalar.rotate_left,
    core.num.Usize.wrapping_mul, core.num.U64.wrapping_mul, UScalar.wrapping_mul,
    core.num.Usize.wrapping_add, UScalar.wrapping_add, UScalar.cast, UScalar.val,
    UScalarTy.numBits]
  have wrap (n : Nat) (hn : n = 64) (a k : BitVec 64) (r : Nat) :
      (BitVec.zeroExtend 64 (((0 + BitVec.zeroExtend n a) * BitVec.zeroExtend n k).rotateLeft r)).toNat =
      ((a * k).rotateLeft r).toNat := by
    subst n
    simp [BitVec.zeroExtend]
  exact wrap _ bits z.bv 17380933483125451205#u64.bv 26#u32.bv.toNat

theorem resultFx (bits : System.Platform.numBits = 64) (t : Slice Std.U8) :
    fx_hash t = (do let z ← hash_bytes t; ok (finish64 z)) := by
  simp only [fx_hash, FxHasher.default, FxHasher.write, bind_ok, Std.bind_assoc]
  congr 1
  funext z
  simpa only [FxHasher.default, bind_ok] using finishCast bits z

theorem plus0 : 0#usize + 8#usize = ok 8#usize := by
  obtain ⟨z,h,hv⟩ := Scan.plus 0#usize 8#usize (by scalar_tac)
  rw [h, show z = 8#usize from UScalar.eq_of_val_eq (by simpa using hv)]

theorem plus8 : 8#usize + 8#usize = ok 16#usize := by
  obtain ⟨z,h,hv⟩ := Scan.plus 8#usize 8#usize (by scalar_tac)
  rw [h, show z = 16#usize from UScalar.eq_of_val_eq (by simpa using hv)]


/-- Long strings use the last sixteen bytes, even when these overlap
the last complete round. -/
theorem long (t b : Slice Std.U8) (x y : Std.U64)
    (h : 16 < t.val.length)
    (hi : Std.Usize) (hsub : t.len - 1#usize = ok hi)
    (hb : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
      t { «end» := hi } = ok b) (hloop : hash_bytes_loop b SEED1 SEED2 = ok (x,y)) :
    (do let z ← hash_bytes t; ok (finish64 z)) = finish_merge_string_hash t x y := by
  obtain ⟨j,hj,hjv⟩ := minus t.len 16#usize (by simp; omega)
  simp at hjv
  simp only [Slice.index_SliceIndexRangeToUsizeSliceInst] at hb
  simp [hash_bytes, show ¬t.val.length ≤ 16 by omega, hsub, hb, hloop, hj,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index,
    core.slice.index.SliceIndexRangeUsizeSlice.index, core.array.TryFromArrayCopySlice.try_from,
    core.result.Result.unwrap, Slice.length, lift, sameMix, hjv, show t.val.length - (t.val.length - 16) = 16 by omega,
    finish_merge_string_hash, merge_hash_tail, core.slice.Slice.last_chunk, show 16 ≤ t.val.length by omega,
    word_at, plus0, plus8, core.array.Array.index, core.ops.index.IndexSlice, Array.to_slice, List.slice_length, finish64]

/-- At exactly sixteen bytes FxHasher uses the short path, while Bald
reads two words from a full tail block. -/
theorem short (t : Slice Std.U8) (h : t.val.length ≤ 16) (hn : 0 < t.val.length) :
    (do let z ← hash_bytes t; ok (finish64 z)) =
      finish_merge_string_hash t FX_MERGE_SEED1 FX_MERGE_SEED2 := by
  by_cases h8 : 8 ≤ t.val.length
  · obtain ⟨j,hj,hv⟩ := minus t.len 8#usize (by simp; omega)
    simp at hv
    by_cases he : 16 ≤ t.val.length
    · have ht : t.val.length = 16 := by omega
      simp [hash_bytes, ht, hj, core.slice.index.SliceIndexRangeFromUsizeSlice.index,
        core.slice.index.SliceIndexRangeUsizeSlice.index, core.array.TryFromArrayCopySlice.try_from,
        core.result.Result.unwrap, Slice.length, lift, sameMix, sameSeed1, sameSeed2, hv,
        finish_merge_string_hash, merge_hash_tail, core.slice.Slice.last_chunk,
        word_at, plus0, plus8, core.array.Array.index, core.ops.index.IndexSlice, Array.to_slice, List.slice_length, finish64]
      simp [show t.val.slice 8 16 = t.val.drop 8 by
        unfold List.slice
        apply List.take_of_length_le
        simp [ht]]
    · simp [hash_bytes, h, h8, hj, core.slice.index.SliceIndexRangeFromUsizeSlice.index,
        core.slice.index.SliceIndexRangeUsizeSlice.index, core.array.TryFromArrayCopySlice.try_from,
        core.result.Result.unwrap, Slice.length, lift, sameMix, sameSeed1, sameSeed2, hv,
        finish_merge_string_hash, merge_hash_tail, core.slice.Slice.last_chunk, he, show t.val.length - (t.val.length - 8) = 8 by omega,
        core.slice.Slice.first_chunk, core.option.Option.unwrap, finish64]
  by_cases h4 : 4 ≤ t.val.length
  · obtain ⟨j,hj,hv⟩ := minus t.len 4#usize (by simp; omega)
    simp at hv
    simp [hash_bytes, h, h8, h4, hj, core.slice.index.SliceIndexRangeFromUsizeSlice.index,
      core.slice.index.SliceIndexRangeUsizeSlice.index, core.array.TryFromArrayCopySlice.try_from,
      core.result.Result.unwrap, Slice.length, lift, sameMix, sameSeed1, sameSeed2, hv,
      finish_merge_string_hash, merge_hash_tail, core.slice.Slice.last_chunk, show ¬16 ≤ t.val.length by omega, show t.val.length - (t.val.length - 4) = 4 by omega,
      core.slice.Slice.first_chunk, core.option.Option.unwrap, finish64]
    simp only [show core.convert.num.FromU64U32.from = @UScalar.cast .U32 .U64 by rfl]
  obtain ⟨j,hj,hv⟩ := minus t.len 1#usize (by simp; omega)
  obtain ⟨k,hk,hw⟩ := Simd.divide t.len 2#usize (by simp)
  simp at hv hw
  obtain ⟨a,ha⟩ := small t 0#usize (by simpa using hn)
  obtain ⟨b,hb⟩ := small t j (by omega)
  obtain ⟨c,hc⟩ := small t k (by omega)
  obtain ⟨d,hd⟩ := shift (UScalar.cast .U64 b)
  simp [hash_bytes, h, h8, h4, hn, hj, hk, ha, hb, hc, hd, lift, sameMix, sameSeed1, sameSeed2,
    finish_merge_string_hash, merge_hash_tail, core.slice.Slice.last_chunk, show ¬16 ≤ t.val.length by omega, finish64]

theorem firstFinish (bits : System.Platform.numBits = 64)
    {h2 : Bool} {s : Slice Std.U8} {pos : Nat} {x y u v : Std.U64}
    (hr : Rounds h2 s pos x y u v) (t : Slice Std.U8)
    (ht : t.val = s.val.take t.val.length) (h : pos < t.val.length)
    (he : t.val.length ≤ pos+16) : fx_hash t = finish_merge_string_hash t x y := by
  rw [resultFx bits]
  by_cases hs : t.val.length ≤ 16
  · cases hr with
    | init => exact short t hs h
    | next => omega
  obtain ⟨i,hi,hiv⟩ := minus t.len 1#usize (by simp; omega)
  simp at hiv
  obtain ⟨b,hb,hbv⟩ := Merge.take t i (by omega)
  have hl : b.val.length = i.val := by rw [hbv, List.length_take]; omega
  have hp : b.val = s.val.take b.val.length := by
    rw [hl,hbv,ht,List.take_take,Nat.min_eq_left (by omega)]
  exact long t b x y (by omega) i hi hb (firstHash hr b hp (by omega) (by omega))

theorem mode (bits : System.Platform.numBits = 64) (h2 : Bool) (s : Slice Std.U8)
    (hs : s.val.length ≤ Isize.max.toNat) (hn : Scan.first s < s.val.length) :
    ∃ (n : Std.Usize) (a b : Std.U64) (t : Slice Std.U8),
      scan_merge_string_hash h2 () s = ok (n,a,b) ∧ n.val = Scan.first s + 1 ∧
      t.val = s.val.take n.val ∧ fx_hash t = ok a ∧
      (if h2 then merge_hash2 t = ok b else b = 0#u64) := by
  obtain ⟨n,a,b,scanOk,len,pos,x,y,u,v,hr,hi,he,t,ht,fxOk,other⟩ := scan h2 s hs hn
  have hl : t.val.length = n.val := by rw [ht, List.length_take]; omega
  have hp : t.val = s.val.take t.val.length := by rw [hl]; exact ht
  refine ⟨n,a,b,t,scanOk,len,ht,?_,?_⟩
  · rw [firstFinish bits hr t hp (by omega) (by omega)]
    exact fxOk
  · cases h2
    · exact other
    · have hlen : t.len = n := UScalar.eq_of_val_eq (by simpa using hl)
      simp only [↓reduceIte, secondHash hr t hp (by omega) (by omega), hlen]
      exact other

/-- On x86-64 both modes return the length including the first NUL and
the default FxHasher of exactly that prefix. The optional hash agrees
with the standalone second hash on the same bytes. -/
theorem equivalent (bits : System.Platform.numBits = 64) (s : Slice Std.U8)
    (hs : s.val.length ≤ Isize.max.toNat) (hn : Scan.first s < s.val.length) :
    ∃ (n : Std.Usize) (a b : Std.U64) (t : Slice Std.U8), n.val = Scan.first s + 1 ∧ t.val = s.val.take n.val ∧
      fx_hash t = ok a ∧ merge_hash2 t = ok b ∧
      scan_merge_string_hash true () s = ok (n,a,b) ∧
      scan_merge_string_hash false () s = ok (n,a,0#u64) := by
  obtain ⟨n,a,b,t,yes,len,ht,fxOk,second⟩ := mode bits true s hs hn
  obtain ⟨m,c,d,r,no,len',hr,fxOk',zero⟩ := mode bits false s hs hn
  have hm : m = n := UScalar.eq_of_val_eq (len'.trans len.symm)
  have he : r = t := Slice.ext _ _ (by rw [hr,hm,ht])
  rw [he,fxOk] at fxOk'
  have ha : c = a := by simpa using fxOk'.symm
  have hd : d = 0#u64 := zero
  exact ⟨n,a,b,t,len,ht,fxOk,second,yes,by rw [hm,ha,hd] at no; exact no⟩

#print axioms equivalent

end Merge
