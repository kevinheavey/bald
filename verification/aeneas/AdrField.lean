import Straight
import Aarch64Encoding

/-! AArch64 ADR immediates and the execute-only long thunk. -/
open Aeneas Aeneas.Std Result bald_aarch64_encoding
namespace AdrField
-- Each rewrite below is used in only one of the two overflow modes.
set_option linter.unusedSimpArgs false

/-- The 21-bit immediate of an ADR instruction. -/
def adrField (w : BitVec 32) : BitVec 21 := w.extractLsb' 5 19 ++ w.extractLsb' 29 2

theorem patch_adr_field (word : Std.U32) (offset : Std.I64) :
    ∃ r, patch_adr word offset = ok r ∧ adrField r.bv = offset.bv.setWidth 21 ∧
      r.bv &&& 0x9f00001f#32 = word.bv &&& 0x9f00001f#32 := by
  refine ⟨_,by straight [patch_adr],?_,?_⟩
  · bitwise [adrField] using word
  · bitwise using word

private theorem determined (a b : BitVec 32) (field : adrField a = adrField b)
    (kept : a &&& 0x9f00001f#32 = b &&& 0x9f00001f#32) : a = b := by
  have whole : ∀ x : BitVec 32, x = (x &&& 0x9f00001f#32) ||| ((adrField x).extractLsb' 0 2).setWidth 32 <<< 29 |||
      ((adrField x).extractLsb' 2 19).setWidth 32 <<< 5 := by
    intro x
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [adrField,BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb',BitVec.getLsbD_append]
    interval_cases k <;> simp
  rw [whole a,whole b,field,kept]

/-- A second patch leaves nothing of the first. -/
theorem patch_adr_overwrites (word : Std.U32) (old new : Std.I64) :
    ∃ stale r, patch_adr word old = ok stale ∧ patch_adr stale new = ok r ∧ patch_adr word new = ok r := by
  obtain ⟨stale,first,_,kept⟩ := patch_adr_field word old
  obtain ⟨r,second,field,kept'⟩ := patch_adr_field stale new
  obtain ⟨q,direct,field',kept''⟩ := patch_adr_field word new
  have : q = r := (UScalar.eq_equiv_bv_eq _ _).mpr
    (determined _ _ (field'.trans field.symm) (by rw [kept'',kept',kept]))
  exact ⟨stale,r,first,second,this ▸ direct⟩

private theorem signed_field (w : BitVec 32) :
    (((((w >>> 5 &&& 524287#32) <<< 2) ||| (w >>> 29 &&& 3#32)).setWidth 64) <<< 43).sshiftRight 43 =
      (adrField w).signExtend 64 := by
  bitwise [adrField,BitVec.getLsbD_signExtend,BitVec.getLsbD_sshiftRight,BitVec.msb_eq_getLsbD_last] using w

theorem adr_immediate_signed (word : Std.U32) :
    ∃ r, adr_immediate word = ok r ∧ r.val = (adrField word.bv).toInt := by
  refine ⟨_,by straight [adr_immediate],?_⟩
  rw [← BitVec.toInt_signExtend_of_le (x := adrField word.bv) (v := 64) (by omega)]
  exact congrArg BitVec.toInt (signed_field word.bv)

private theorem down (x : Std.U64) (s : Std.Usize) (h : s.val < 64) : x >>> s = ok ⟨x.bv >>> s.val⟩ ∧
    Std.U64.wrapping_shr x (UScalar.cast .U32 s) = ⟨x.bv >>> s.val⟩ := by
  constructor
  · change UScalar.shiftRight x s.val = _
    simp only [UScalar.shiftRight,show s.val < UScalarTy.U64.numBits from h,ite_true]
    rfl
  · refine (UScalar.eq_equiv_bv_eq _ _).mpr (congrArg x.bv.ushiftRight ?_)
    change (s.bv.setWidth 32).toNat % 64 = s.val
    rw [BitVec.toNat_setWidth]
    change s.val % 2^32 % 64 = s.val
    omega

/-- Insert a 16-bit value at bit 5. -/
def withHalf (word value : BitVec 32) : BitVec 32 :=
  (word &&& ~~~(0xffff#32 <<< 5)) ||| ((value &&& 0xffff#32) <<< 5)

private theorem patch_half (word value : Std.U32) :
    patch_field word 5#u32 16#u32 value = ok ⟨withHalf word.bv value.bv⟩ := by
  have a : (32#u32 : Std.U32) - 16#u32 = ok 16#u32 := Straight.sub _ _ (by decide)
  have b : (1#u64 : Std.U64) <<< 16#u32 = ok 65536#u64 := Straight.shlBy _ _ (by decide)
  have b' : Std.U64.wrapping_shl 1#u64 16#u32 = 65536#u64 := Straight.shlU64By _ _ (by decide)
  have c : (65536#u64 : Std.U64) - 1#u64 = ok 65535#u64 := Straight.sub _ _ (by decide)
  have c' : Std.U64.wrapping_sub 65536#u64 1#u64 = 65535#u64 := rfl
  have d : UScalar.cast .U32 65535#u64 = 65535#u32 := rfl
  have e : ∀ x : Std.U32, x <<< 5#u32 = ok ⟨x.bv <<< 5⟩ := fun x => Straight.shlBy _ _ (by decide)
  have e' : ∀ x : Std.U32, Std.U32.wrapping_shl x 5#u32 = ⟨x.bv <<< 5⟩ := fun x => rfl
  simp only [patch_field,massert,a,b,b',c,c',d,e,e',lift,bind_ok,show (16#u32 : Std.U32) > 0#u32 by decide,
    show (16#u32 : Std.U32) ≤ 32#u32 by decide,show (5#u32 : Std.U32) ≤ 16#u32 by decide,ite_true]
  rfl

/-- `movz x16, #0` first, then `movk x16, #0, lsl #(16 * part)`. -/
def moveOp (part : Nat) : BitVec 32 :=
  if part = 0 then 0xd2800010#32 else 0xf2800010#32 ||| BitVec.ofNat 32 part <<< 21

private def move (value : Std.U64) (part : Nat) : Std.U32 :=
  ⟨withHalf (moveOp part) ((value.bv >>> (16*part)).setWidth 32)⟩

open core.iter.adapters.enumerate core.slice.iter in
private theorem turn (value : Std.U64) (s : Slice Std.U32) (part : Std.Usize) (four : s.val.length = 4)
    (lt : part.val < 4) (back : Enumerate (IterMut Std.U32) → Enumerate (IterMut Std.U32)) :
    ∃ next : Std.Usize, next.val = part.val + 1 ∧
      thunk.xo_words_loop.body value ⟨⟨s,part.val⟩,part⟩ back = ok (.cont (⟨⟨s,part.val+1⟩,next⟩,
        fun e => back { e with iter := { e.iter with slice := e.iter.slice.setAtNat part.val (move value part.val) } })) := by
  obtain ⟨next,a,a',nv⟩ := Straight.plusSize part 1#usize (by scalar_tac)
  obtain ⟨bits,b,b',bv⟩ := Straight.timesSize part 16#usize (by scalar_tac)
  have bv : bits.val = 16 * part.val := by simp at bv; omega
  obtain ⟨c,c'⟩ := down value bits (by omega)
  refine ⟨next,by simpa using nv,?_⟩
  have len : part.val < s.len.val := by simp [four]; omega
  simp only [thunk.xo_words_loop.body,IteratorEnumerate.next_mut,IteratorIterMut.next,
    core.iter.traits.iterator.IteratorSliceIterMut,len,_root_.dite_true,a,uncurry,bind_ok,lift]
  have half : ∀ op : Std.U32, op.bv = moveOp part.val →
      patch_field op 5#u32 16#u32 (UScalar.cast .U32 (⟨value.bv >>> bits.val⟩ : Std.U64)) = ok (move value part.val) := by
    intro op h
    rw [patch_half,h,bv]
    rfl
  by_cases zero : part = 0#usize
  · have z : part.val = 0 := by simp [zero]
    rw [ite_eq_left zero]
    simp only [uncurry,bind_ok,b,b',c,c',half 3531603984#u32 (by rw [z]; rfl)]
    rfl
  · have z : part.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq (by simpa using h))
    rw [ite_eq_right zero]
    have shift : (UScalar.cast .U32 part) <<< 21#i32 = ok ⟨(UScalar.cast .U32 part).bv <<< 21⟩ :=
      Straight.shl _ _ (by decide)
    have shift' : Std.U32.wrapping_shl (UScalar.cast .U32 part) (IScalar.hcast .U32 21#i32) =
        ⟨(UScalar.cast .U32 part).bv <<< 21⟩ := Straight.shlU32 _ _ (by decide)
    have op : ((4068474896#u32 : Std.U32) ||| ⟨(UScalar.cast .U32 part).bv <<< 21⟩).bv = moveOp part.val := by
      rw [moveOp,ite_eq_right z]
      have same : part.bv.setWidth 32 = BitVec.ofNat 32 part.val := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat]
        rfl
      change 0xf2800010#32 ||| part.bv.setWidth 32 <<< 21 = _
      rw [same]
    simp only [uncurry,bind_ok,b,b',c,c',shift,shift',half _ op]
    rfl

open core.iter.adapters.enumerate core.slice.iter in
private def put (value : Std.U64) (k : Nat) (e : Enumerate (IterMut Std.U32)) : Enumerate (IterMut Std.U32) :=
  { e with iter := { e.iter with slice := e.iter.slice.setAtNat k (move value k) } }

open core.iter.adapters.enumerate core.slice.iter in
private theorem rounds (value : Std.U64) (s : Slice Std.U32) (four : s.val.length = 4) :
    ∃ fin, thunk.xo_words_loop ⟨⟨s,0⟩,0#usize⟩ (fun e => e) value = ok (⟨⟨s,4⟩,4#usize⟩,fin) ∧
      (Enumerate.iter (fin ⟨⟨s,4⟩,4#usize⟩)).slice.val = [move value 0,move value 1,move value 2,move value 3] := by
  have at_ : ∀ (n : Std.Usize) (k : Nat), n.val = k → ∀ back, k < 4 → ∃ next : Std.Usize, next.val = k + 1 ∧
      thunk.xo_words_loop.body value ⟨⟨s,k⟩,n⟩ back =
        ok (.cont (⟨⟨s,k+1⟩,next⟩,fun e => back (put value k e))) := by
    rintro n k rfl back lt
    exact turn value s n four lt back
  obtain ⟨n1,v1,r1⟩ := at_ 0#usize 0 (by simp) (fun e => e) (by omega)
  obtain ⟨n2,v2,r2⟩ := at_ n1 1 v1 (fun e => put value 0 e) (by omega)
  obtain ⟨n3,v3,r3⟩ := at_ n2 2 v2 (fun e => put value 0 (put value 1 e)) (by omega)
  obtain ⟨n4,v4,r4⟩ := at_ n3 3 v3 (fun e => put value 0 (put value 1 (put value 2 e))) (by omega)
  obtain rfl : n4 = 4#usize := UScalar.eq_of_val_eq (by simpa using v4)
  have stop : ∀ back, thunk.xo_words_loop.body value ⟨⟨s,4⟩,4#usize⟩ back =
      ok (.done (⟨⟨s,4⟩,4#usize⟩,fun e => back (Enumerate.mk e.iter e.count))) := by
    intro back
    have len : ¬ 4 < s.len.val := by simp [four]
    simp only [thunk.xo_words_loop.body,IteratorEnumerate.next_mut,IteratorIterMut.next,
      core.iter.traits.iterator.IteratorSliceIterMut,len,_root_.dite_false,uncurry,bind_ok]
  refine ⟨fun e => put value 0 (put value 1 (put value 2 (put value 3 (Enumerate.mk e.iter e.count)))),?_,?_⟩
  · rw [thunk.xo_words_loop,loop.eq_def]
    simp only [r1,bind_ok]
    rw [loop.eq_def]
    simp only [r2,bind_ok]
    rw [loop.eq_def]
    simp only [r3,bind_ok]
    rw [loop.eq_def]
    simp only [r4,bind_ok]
    rw [loop.eq_def]
    simp only [stop,bind_ok]
  · obtain ⟨a,b,c,d,parts⟩ := List.length_eq_four.mp four
    simp [put,Slice.setAtNat,parts]

/-- The words an execute-only thunk writes, with its 16-bit parts lowest first. -/
def thunkWords (value : Std.U64) (pic : Bool) : List Std.U32 :=
  [move value 0,move value 1,move value 2,move value 3] ++
    if pic then [0x10000011#u32,0x8b100230#u32,0xd61f0200#u32] else [0xd61f0200#u32,NOP,NOP]

private theorem set_word (words : Array Std.U32 7#usize) (i : Std.Usize) (x : Std.U32) {xs : List Std.U32}
    (held : words.val = xs) (lt : i.val < 7) :
    ∃ r, Array.update words i x = ok r ∧ r.val = xs.set i.val x := by
  subst held
  have ⟨r,eq,same⟩ := Straight.result (Array.update_spec words i x (by simpa using lt))
  exact ⟨r,eq,by rw [same]; simp⟩

private theorem written (address target : Std.U64) (pic : Bool) :
    ∃ words, thunk.xo_words address target pic = ok words ∧ words.val =
      thunkWords (if pic then core.num.U64.wrapping_sub target (core.num.U64.wrapping_add address 16#u64) else target) pic := by
  generalize aim : (if pic then core.num.U64.wrapping_sub target (core.num.U64.wrapping_add address 16#u64)
    else target) = value
  have source : (if pic then do
      let i ← lift (core.num.U64.wrapping_add address 16#u64)
      ok (core.num.U64.wrapping_sub target i)
    else ok target) = ok value := by
    rw [← aim]
    cases pic <;> simp [lift]
  rw [thunk.xo_words,source,bind_ok]
  have room : (4#usize : Std.Usize) ≤ (Array.repeat 7#usize NOP).to_slice.length := by
    simp [Array.repeat]
  obtain ⟨s,rest,borrow,four,close⟩ : ∃ s rest, core.slice.index.SliceIndexRangeToUsizeSlice.index_mut
      { «end» := 4#usize } (Array.repeat 7#usize NOP).to_slice = ok (s,rest) ∧ s.val.length = 4 ∧
      ∀ t : Slice Std.U32, t.val.length = 4 → (rest t).val = t.val ++ [NOP,NOP,NOP] := by
    rw [core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,ite_eq_left room]
    refine ⟨_,_,rfl,by simp [List.slice,Array.repeat],?_⟩
    intro t four
    obtain ⟨a,b,c,d,parts⟩ := List.length_eq_four.mp four
    simp [parts,Array.repeat,List.setSlice!]
  have open_ : core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32)) (Array.repeat 7#usize NOP) { «end» := 4#usize } =
        ok (s,fun t => Array.from_slice (Array.repeat 7#usize NOP) (rest t)) := by
    rw [core.array.Array.index_mut]
    have same : (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32)).index_mut
        (Array.repeat 7#usize NOP).to_slice { «end» := 4#usize } = ok (s,rest) := borrow
    rw [same]
    exact bind_ok (s,rest) _
  obtain ⟨fin,loop,wrote⟩ := rounds value s four
  simp only [open_,uncurry,bind_ok,core.slice.Slice.iter_mut,
    core.iter.traits.iterator.Iterator.enumerate.trait_default_mut,loop]
  have first := close _ (by rw [wrote]; rfl)
  rw [wrote] at first
  rw [← Array.from_slice_val (Array.repeat 7#usize NOP) _ (by rw [first]; rfl)] at first
  cases pic
  · simp only [Bool.false_eq_true,ite_false]
    refine (set_word _ 4#usize _ first (by decide)).imp fun w h => ⟨h.1,?_⟩
    rw [h.2]
    rfl
  · simp only [ite_true]
    obtain ⟨w4,h4,v4⟩ := set_word _ 4#usize 0x10000011#u32 first (by decide)
    obtain ⟨w5,h5,v5⟩ := set_word w4 5#usize 0x8b100230#u32 v4 (by decide)
    obtain ⟨w6,h6,v6⟩ := set_word w5 6#usize 0xd61f0200#u32 v5 (by decide)
    refine ⟨w6,?_,v6⟩
    simp only [h4,h5,h6,bind_ok]

/-- The value the four moves leave in x16. -/
def loaded (words : List Std.U32) : BitVec 64 :=
  (words[0]!.bv.extractLsb' 5 16).setWidth 64 ||| (words[1]!.bv.extractLsb' 5 16).setWidth 64 <<< 16 |||
    (words[2]!.bv.extractLsb' 5 16).setWidth 64 <<< 32 ||| (words[3]!.bv.extractLsb' 5 16).setWidth 64 <<< 48

private theorem four_halves (v : BitVec 64) :
    ((withHalf (moveOp 0) ((v >>> 0).setWidth 32)).extractLsb' 5 16).setWidth 64 |||
      ((withHalf (moveOp 1) ((v >>> 16).setWidth 32)).extractLsb' 5 16).setWidth 64 <<< 16 |||
      ((withHalf (moveOp 2) ((v >>> 32).setWidth 32)).extractLsb' 5 16).setWidth 64 <<< 32 |||
      ((withHalf (moveOp 3) ((v >>> 48).setWidth 32)).extractLsb' 5 16).setWidth 64 <<< 48 = v := by
  bitwise [withHalf,moveOp] using v

private theorem op_kept (op v : BitVec 32) : withHalf op v &&& 0xffe0001f#32 = op &&& 0xffe0001f#32 := by
  bitwise [withHalf] using v

/-- The thunk is `movz`/`movk` x16 with parts 0 to 3, then a branch to x16, which holds `target`
once the relative form has added the address of its ADR. -/
theorem xo_words_reconstructs (address target : Std.U64) (pic : Bool) :
    ∃ words, thunk.xo_words address target pic = ok words ∧
      (∀ part < 4, words.val[part]!.bv &&& 0xffe0001f#32 = moveOp part) ∧
      loaded words.val + (if pic then address.bv + 16#64 else 0#64) = target.bv ∧
      words.val.drop 4 = (if pic then [0x10000011#u32,0x8b100230#u32,0xd61f0200#u32] else [0xd61f0200#u32,NOP,NOP]) ∧
      thunk.xo_size pic = ok (if pic then 28#u64 else 20#u64) := by
  obtain ⟨words,run,held⟩ := written address target pic
  refine ⟨words,run,?_,?_,?_,?_⟩
  · intro part lt
    rw [held]
    interval_cases part <;> exact (op_kept _ _).trans (by decide)
  · rw [held]
    have all := four_halves (if pic then core.num.U64.wrapping_sub target (core.num.U64.wrapping_add address 16#u64)
      else target).bv
    refine (congrArg (· + _) all).trans ?_
    cases pic
    · exact BitVec.add_zero _
    · exact BitVec.sub_add_cancel _ _
  · rw [held]
    cases pic <;> rfl
  · cases pic <;> rfl

#print axioms patch_adr_field
#print axioms patch_adr_overwrites
#print axioms adr_immediate_signed
#print axioms xo_words_reconstructs

end AdrField
