import NativeArgv
import OwnedText

/-! The hexadecimal text of a native argument gives back its bytes, however many there are. -/
open Aeneas Aeneas.Std Result ControlFlow bald_native_argv
namespace NativeHex
set_option linter.unusedSimpArgs false

variable {σ : Type} [Foreign σ]

open OwnedText (bytes)

/-- `String::push_str`. -/
theorem append (t : String) (s : Str) (valid : s.utf8.IsValidUTF8) :
    ∃ u, alloc.string.String.push_str t s = ok u ∧ bytes u = bytes t ++ Slice.val s := by
  obtain ⟨u,run,is⟩ := OwnedText.copy s valid
  exact ⟨t ++ u,by simp only [alloc.string.String.push_str,run,bind_ok],by rw [OwnedText.join,is]⟩

def hex (n : Nat) : Std.U8 := push_hex.HEX.val[n]!

def pair (b : Std.U8) : Std.Array Std.U8 2#usize := Array.make 2#usize [hex (b.val / 16),hex (b.val % 16)]

/-- Two lower case digits for each byte. -/
def digits (bs : List Std.U8) : List Std.U8 := bs.flatMap fun b => (pair b).val

theorem count (bs : List Std.U8) : (digits bs).length = 2 * bs.length := by
  unfold digits
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [List.flatMap_cons,List.length_append,ih,(pair b).property,List.length_cons,Nat.mul_succ,Nat.add_comm]; rfl

/-- No digit is a byte that a marker ends in or that an option starts with. -/
theorem plain (bs : List Std.U8) : ∀ d ∈ digits bs, 48 ≤ d.val ∧ d.val ≠ 61 := by
  have all : ∀ n < 16, 48 ≤ (hex n).val ∧ (hex n).val ≠ 61 := by decide +kernel
  intro d inside
  obtain ⟨b,-,at_⟩ := List.mem_flatMap.mp inside
  have small : b.val < 256 := b.bv.isLt
  have at_ : d = hex (b.val / 16) ∨ d = hex (b.val % 16) := by simpa [pair] using at_
  rcases at_ with rfl | rfl
  · exact all _ (by omega)
  · exact all _ (by omega)

private theorem push_ascii (t : String) (n : Nat) (small : n < 16) :
    bytes (t.push (Char.ofNat (hex n).val)) = bytes t ++ [hex n] := by
  have all : ∀ n < 16, ([Char.ofNat (hex n).val].utf8Encode.data.toList.map fun b => (⟨b.toBitVec⟩ : Std.U8)) = [hex n] := by decide +kernel
  rw [bytes,alloc.string.String.bytes,String.toByteArray_push,ByteArray.data_append,Array.toList_append,List.map_append,all n small]
  rfl

private theorem pick (n : Nat) (i : Std.Usize) (is : i.val = n) (small : n < 16) : Array.index_usize push_hex.HEX i = ok (hex n) := by
  have len : push_hex.HEX.val.length = 16 := by simp
  simp [Array.index_usize,hex,is,List.getElem?_eq_getElem (show n < push_hex.HEX.val.length by omega),
    getElem!_pos push_hex.HEX.val n (by omega)]

private theorem widen (x : Std.U8) : (core.convert.num.FromUsizeU8.from x).val = x.val := by
  change (BitVec.setWidth System.Platform.numBits x.bv).toNat = _
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.bv.isLt (Nat.pow_le_pow_right (by decide) (by
    rcases System.Platform.numBits_eq with h | h <;> omega)))

private theorem high (b : Std.U8) : ∃ z, b >>> 4#i32 = ok z ∧ Std.U8.wrapping_shr b (IScalar.hcast .U32 4#i32) = z ∧ z.val = b.val / 16 := by
  refine ⟨⟨b.bv >>> 4⟩,Straight.shr b 4#i32 (by decide),?_,?_⟩
  · exact (UScalar.eq_equiv_bv_eq _ _).mpr rfl
  · change (b.bv >>> 4).toNat = _
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    rfl

private theorem writes (bs : List Std.U8) (i : core.slice.iter.Iter Std.U8)
    (yields : (core.iter.traits.iterator.IteratorSliceIter Std.U8).Yields i bs) (t : String) :
    ∃ u, push_hex_loop i t = ok u ∧ bytes u = bytes t ++ digits bs := by
  induction yields generalizing t with
  | nil stop =>
    have stop : core.slice.iter.IteratorSliceIter.next _ = _ := stop
    refine ⟨t,?_,by simp [digits]⟩
    unfold push_hex_loop
    rw [loop.eq_def]
    simp [push_hex_loop.body,stop]
  | @cons i j b bs next _ ih =>
    have next : core.slice.iter.IteratorSliceIter.next _ = _ := next
    have small : b.val < 256 := b.bv.isLt
    obtain ⟨z,shift,shifted,zv⟩ := high b
    have low : (b &&& 15#u8).val = b.val % 16 := by rw [UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 4
    have at1 := pick (b.val / 16) (core.convert.num.FromUsizeU8.from z) (by rw [widen,zv]) (by omega)
    have at2 := pick (b.val % 16) (core.convert.num.FromUsizeU8.from (b &&& 15#u8)) (by rw [widen,low]) (by omega)
    obtain ⟨u,run,is⟩ := ih ((t.push (Char.ofNat (hex (b.val / 16)).val)).push (Char.ofNat (hex (b.val % 16)).val))
    refine ⟨u,?_,?_⟩
    · have step : push_hex_loop.body i t =
          ok (cont (j,(t.push (Char.ofNat (hex (b.val / 16)).val)).push (Char.ofNat (hex (b.val % 16)).val))) := by
        simp only [push_hex_loop.body,next,uncurry,bind_ok,lift,shift,shifted,at1,at2,core.char.convert.FromCharU8.from,
          alloc.string.String.push]
      unfold push_hex_loop
      rw [loop.eq_def]
      simp only [step,bind_ok]
      exact run
    · rw [is,push_ascii _ _ (by omega),push_ascii _ _ (by omega)]
      simp [digits,pair]

theorem push_exact (t : String) (word : Slice Std.U8) :
    ∃ u, push_hex t word = ok u ∧ bytes u = bytes t ++ digits word.val := by
  simp only [push_hex,show SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter word = ok ⟨word,0⟩ from rfl,bind_ok]
  exact writes word.val ⟨word,0⟩ (core.iter.traits.iterator.Iterator.Yields.ofSlice word 0) t

private theorem digit (n : Nat) (small : n < 16) : ∃ d : Std.U8, hex_digit (hex n) = ok (some d) ∧ d.val = n := by
  have ten : ∀ n < 10, (hex n).val = 48 + n := by decide +kernel
  have more : ∀ n < 16, 10 ≤ n → (hex n).val = 87 + n := by decide +kernel
  unfold hex_digit
  have zero_ : 48#u8 ≤ hex n ↔ 48 ≤ (hex n).val := Iff.rfl
  have nine : hex n ≤ 57#u8 ↔ (hex n).val ≤ 57 := Iff.rfl
  have a_ : 97#u8 ≤ hex n ↔ 97 ≤ (hex n).val := Iff.rfl
  have f_ : hex n ≤ 102#u8 ↔ (hex n).val ≤ 102 := Iff.rfl
  simp only [zero_,nine,a_,f_]
  by_cases h : n < 10
  · have is := ten n h
    obtain ⟨d,run,runw,dv⟩ : ∃ d, hex n - 48#u8 = ok d ∧ Std.U8.wrapping_sub (hex n) 48#u8 = d ∧ d.val = n :=
      ⟨_,Straight.sub (hex n) 48#u8 (by rw [is]; exact Nat.le_add_right ..),rfl,by
        change ((hex n).bv - 48#8).toNat = _
        rw [BitVec.toNat_sub]
        change (2 ^ 8 - 48 + (hex n).val) % 2 ^ 8 = _
        omega⟩
    exact ⟨d,by simp [is,run,runw,lift,show 48 + n ≤ 57 by omega],dv⟩
  · have is := more n small (by omega)
    obtain ⟨c,run,runw,cv⟩ : ∃ d, hex n - 97#u8 = ok d ∧ Std.U8.wrapping_sub (hex n) 97#u8 = d ∧ d.val = n - 10 :=
      ⟨_,Straight.sub (hex n) 97#u8 (by rw [is]; exact (show 97 ≤ 87 + n by omega)),rfl,by
        change ((hex n).bv - 97#8).toNat = _
        rw [BitVec.toNat_sub]
        change (2 ^ 8 - 97 + (hex n).val) % 2 ^ 8 = _
        omega⟩
    obtain ⟨d,add,addw,dv⟩ : ∃ d, c + 10#u8 = ok d ∧ Std.U8.wrapping_add c 10#u8 = d ∧ d.val = n :=
      ⟨_,Straight.add c 10#u8 (by rw [cv]; exact Nat.le_trans (show n - 10 + 10 ≤ 255 by omega) (by simp [UScalar.max,U8.max_eq])),rfl,by
        refine (BitVec.toNat_add c.bv 10#8).trans ?_
        change (c.val + 10) % 256 = _
        omega⟩
    exact ⟨d,by simp [is,run,runw,add,addw,lift,show ¬ 87 + n ≤ 57 by omega,show 48 ≤ 87 + n by omega,show 97 ≤ 87 + n by omega,
      show 87 + n ≤ 102 by omega],dv⟩

private theorem byte_exact (b : Std.U8) : hex_byte (pair b) = ok (some b) := by
  have small : b.val < 256 := b.bv.isLt
  obtain ⟨x,dx,xv⟩ := digit (b.val / 16) (by omega)
  obtain ⟨y,dy,yv⟩ := digit (b.val % 16) (by omega)
  have first : Array.index_usize (pair b) 0#usize = ok (hex (b.val / 16)) := by simp [pair,Array.index_usize]
  have second : Array.index_usize (pair b) 1#usize = ok (hex (b.val % 16)) := by simp [pair,Array.index_usize]
  obtain ⟨m,mul,mulw,mv⟩ : ∃ m, x * 16#u8 = ok m ∧ Std.U8.wrapping_mul x 16#u8 = m ∧ m.val = b.val / 16 * 16 := by
    refine ⟨_,Straight.mul x 16#u8 (by rw [xv]; exact Nat.le_trans (show b.val / 16 * 16 ≤ 255 by omega) (by simp [UScalar.max,U8.max_eq])),rfl,?_⟩
    change (x.bv * 16#8).toNat = _
    rw [BitVec.toNat_mul]
    change x.val * 16 % 256 = _
    omega
  obtain ⟨a,add,addw,av⟩ : ∃ a, m + y = ok a ∧ Std.U8.wrapping_add m y = a ∧ a.val = b.val := by
    refine ⟨_,Straight.add m y (by rw [mv,yv]; exact Nat.le_trans (show b.val / 16 * 16 + b.val % 16 ≤ 255 by omega) (by simp [UScalar.max,U8.max_eq])),rfl,?_⟩
    refine (BitVec.toNat_add m.bv y.bv).trans ?_
    change (m.val + y.val) % 256 = _
    omega
  obtain rfl := UScalar.eq_of_val_eq av
  simp only [hex_byte,first,second,dx,dy,mul,mulw,add,addw,lift,bind_ok]

private theorem reads (bs : List Std.U8) (i : core.slice.iter.Iter (Std.Array Std.U8 2#usize))
    (yields : (core.iter.traits.iterator.IteratorSliceIter (Std.Array Std.U8 2#usize)).Yields i (bs.map pair))
    (valid : Bool) (v : alloc.vec.Vec Std.U8) (few : v.val.length + bs.length ≤ Std.Usize.max) :
    ∃ w : alloc.vec.Vec Std.U8, payload_bytes_loop i valid v = ok (valid,w) ∧ w.val = v.val ++ bs := by
  induction bs generalizing i v with
  | nil =>
    cases yields with | nil stop =>
    have stop : core.slice.iter.IteratorSliceIter.next _ = _ := stop
    refine ⟨v,?_,by simp⟩
    unfold payload_bytes_loop
    rw [loop.eq_def]
    simp [payload_bytes_loop.body,stop]
  | cons b bs ih =>
    cases yields with | @cons _ j _ _ next rest =>
    have next : core.slice.iter.IteratorSliceIter.next _ = _ := next
    simp only [List.length_cons] at few
    obtain ⟨p,push,pv⟩ := Straight.result (alloc.vec.Vec.push_spec v b (by omega))
    obtain ⟨w,run,is⟩ := ih _ rest p (by rw [pv]; simp; omega)
    refine ⟨w,?_,by rw [is,pv]; simp⟩
    have step : payload_bytes_loop.body i valid v = ok (cont (j,valid,p)) := by
      simp only [payload_bytes_loop.body,next,uncurry,bind_ok,byte_exact,push]
    unfold payload_bytes_loop
    rw [loop.eq_def]
    simp only [step,bind_ok]
    exact run

theorem contains {T : Type} [DecidableEq T] (inst : core.cmp.PartialEq T T) (same : ∀ x y, inst.eq x y = ok (decide (x = y)))
    (v : alloc.vec.Vec T) (x : T) : core.slice.Slice.contains inst (alloc.vec.Vec.deref v) x = ok (decide (x ∈ v.val)) := by
  unfold core.slice.Slice.contains
  have view : (alloc.vec.Vec.deref v).val = v.val := Slice.from_val ..
  rw [view]
  generalize v.val = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.anyM,same]
    by_cases e : x = a <;> simp [e,ih,pure]

/-- The bytes come back from their digits, except that a NUL is refused. -/
theorem payload_exact (s : Str) (bs : List Std.U8) (is : Slice.val s = digits bs) :
    if 0#u8 ∈ bs then ∃ e, payload_bytes s = ok (.Err e) else ∃ w : alloc.vec.Vec Std.U8, payload_bytes s = ok (.Ok w) ∧ w.val = bs := by
  have len : (Slice.len s).val = 2 * bs.length := by simpa [is] using count bs
  have few : bs.length ≤ Std.Usize.max := by have := (Slice.len s).hBounds; scalar_tac
  obtain ⟨d,div,-⟩ := Straight.result (Usize.div_spec (Slice.len s) (y := 2#usize) (by simp))
  let chunks : Slice (Std.Array Std.U8 2#usize) := .from (bs.map pair) (by rw [List.length_map]; exact few)
  have cv : chunks.val = bs.map pair := Slice.from_val ..
  have split_ := core.slice.Slice.as_chunks.exact 2#usize (s : Slice Std.U8) chunks (by simp) (by rw [cv,List.flatMap_map]; exact is)
  have yields := core.iter.traits.iterator.Iterator.Yields.ofSlice chunks 0
  rw [List.drop_zero,cv] at yields
  obtain ⟨w,run,wv⟩ := reads bs _ yields true (alloc.vec.Vec.with_capacity Std.U8 d) (by simpa [alloc.vec.Vec.with_capacity] using few)
  have wv : w.val = bs := by simpa [alloc.vec.Vec.with_capacity] using wv
  have even : core.num.Usize.is_multiple_of (Slice.len s) 2#usize = ok true := by
    obtain ⟨r,run,is⟩ := Straight.result (UScalar.is_multiple_of.spec (Slice.len s) 2#usize)
    exact run.trans (congrArg ok (by rw [is]; simp [len]))
  have nul : core.slice.Slice.contains core.cmp.PartialEqU8 (alloc.vec.Vec.deref w) 0#u8 = ok (decide (0#u8 ∈ bs)) := by
    rw [← wv]
    refine (contains core.cmp.PartialEqU8 (fun _ _ => rfl) w 0#u8).trans (congrArg ok ?_)
    congr
  have run' : payload_bytes_loop ⟨chunks,0⟩ true (alloc.vec.Vec.with_capacity Std.U8 d) = ok (true,w) := run
  have whole : payload_bytes s = (if 0#u8 ∈ bs then (do
      let e ← core.convert.IntoFrom.into alloc.string.String.Insts.CoreConvertFromShared0Str (toStr "NUL in native input path")
      ok (core.result.Result.Err e)) else ok (core.result.Result.Ok w)) := by
    unfold payload_bytes
    refine (Straight.pass (x := Slice.len s) rfl _).trans ?_
    refine (Straight.pass even _).trans ?_
    refine (Straight.pass div _).trans ?_
    refine (Straight.pass (x := (s : Slice Std.U8)) rfl _).trans ?_
    refine (Straight.pass split_ _).trans ?_
    refine (Straight.pass (x := (⟨chunks,0⟩ : core.slice.iter.Iter (Std.Array Std.U8 2#usize))) rfl _).trans ?_
    refine (Straight.pass run' _).trans ?_
    simp only [uncurry,ite_true,nul,bind_ok,decide_eq_true_eq]
  rw [whole]
  split
  · have := OwnedText.owned "NUL in native input path" (by rw [U32.max_eq]; decide +kernel)
    exact ⟨_,Straight.pass this _⟩
  · exact ⟨w,rfl,wv⟩

end NativeHex

open NativeHex
#print axioms payload_exact
