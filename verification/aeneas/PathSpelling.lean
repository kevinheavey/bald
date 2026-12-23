import InputFileName
import Straight

/-! A file name of any bytes has one text spelling, which gives back those bytes. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_input_file_name
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

def octets (t : String) : List Nat := t.toByteArray.data.toList.map UInt8.toNat

/-- The UTF-8 bytes of an encoded name. -/
def spelled : alloc.borrow.Cow Str String → List Nat
  | .Borrowed s => (Slice.val s).map (·.val)
  | .Owned t => octets t

/-- The bytes of a decoded name. -/
def named : alloc.borrow.Cow (Slice Std.U8) (alloc.vec.Vec Std.U8) → List Std.U8
  | .Borrowed s => s.val
  | .Owned v => v.val

private def hex (n : Nat) : Std.U8 := escape.HEX.val[n]!

private def pair (b : Std.U8) : Std.Array Std.U8 2#usize := Array.make 2#usize [hex (b.val / 16),hex (b.val % 16)]

private theorem push_ascii (t : String) (n : Nat) (small : n < 16) :
    octets (t.push (Char.ofNat (hex n).val)) = octets t ++ [(hex n).val] := by
  have all : ∀ n < 16, ([Char.ofNat (hex n).val].utf8Encode.data.toList.map UInt8.toNat) = [(hex n).val] := by decide +kernel
  rw [octets,String.toByteArray_push,ByteArray.data_append,Array.toList_append,List.map_append,all n small]
  rfl

private theorem pick (n : Nat) (i : Std.Usize) (is : i.val = n) (small : n < 16) : Array.index_usize escape.HEX i = ok (hex n) := by
  have len : escape.HEX.val.length = 16 := by simp
  simp [Array.index_usize,hex,is,List.getElem?_eq_getElem (show n < escape.HEX.val.length by omega),
    getElem!_pos escape.HEX.val n (by omega)]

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
    ∃ u, escape_loop i t = ok u ∧ octets u = octets t ++ (bs.flatMap fun b => (pair b).val).map (·.val) := by
  induction yields generalizing t with
  | nil stop =>
    have stop : core.slice.iter.IteratorSliceIter.next _ = _ := stop
    refine ⟨t,?_,by simp⟩
    unfold escape_loop
    rw [loop.eq_def]
    simp [escape_loop.body,stop]
  | @cons i j b bs next _ ih =>
    have next : core.slice.iter.IteratorSliceIter.next _ = _ := next
    have small : b.val < 256 := b.bv.isLt
    obtain ⟨z,shift,shifted,zv⟩ := high b
    have low : (b &&& 15#u8).val = b.val % 16 := by rw [UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 4
    have at1 := pick (b.val / 16) (core.convert.num.FromUsizeU8.from z) (by rw [widen,zv]) (by omega)
    have at2 := pick (b.val % 16) (core.convert.num.FromUsizeU8.from (b &&& 15#u8)) (by rw [widen,low]) (by omega)
    obtain ⟨u,run,is⟩ := ih ((t.push (Char.ofNat (hex (b.val / 16)).val)).push (Char.ofNat (hex (b.val % 16)).val))
    refine ⟨u,?_,?_⟩
    · have step : escape_loop.body i t =
          ok (cont (j,(t.push (Char.ofNat (hex (b.val / 16)).val)).push (Char.ofNat (hex (b.val % 16)).val))) := by
        simp only [escape_loop.body,next,uncurry,bind_ok,lift,shift,shifted,at1,at2,core.char.convert.FromCharU8.from,
          alloc.string.String.push]
      unfold escape_loop
      rw [loop.eq_def]
      simp only [step,bind_ok]
      exact run
    · rw [is,push_ascii _ _ (by omega),push_ascii _ _ (by omega)]
      simp [pair]

private theorem escaped (bytes : Slice Std.U8) (few : 1 + bytes.val.length * 2 ≤ Std.Usize.max) :
    ∃ t, escape bytes = ok t ∧ octets t = 0 :: (bytes.val.flatMap fun b => (pair b).val).map (·.val) := by
  obtain ⟨m,mul,mulw,mv⟩ := Straight.timesSize (Slice.len bytes) 2#usize (by simpa using (by omega : bytes.val.length * 2 ≤ Std.Usize.max))
  have mv : m.val = bytes.val.length * 2 := by simpa using mv
  obtain ⟨n,add,addw,-⟩ := Straight.plusSize 1#usize m (by rw [mv]; exact few)
  obtain ⟨t,run,is⟩ := writes bytes.val ⟨bytes,0⟩ (core.iter.traits.iterator.Iterator.Yields.ofSlice bytes 0) (String.push "" '\x00')
  refine ⟨t,?_,by rw [is]; rfl⟩
  simp only [escape,mul,mulw,add,addw,lift,bind_ok,alloc.string.String.with_capacity,alloc.string.String.push,
    show SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter bytes = ok ⟨bytes,0⟩ from rfl]
  exact run

private theorem digit (n : Nat) (small : n < 16) : ∃ d : Std.U8,
    decode.closure.Insts.CoreOpsFunctionFnTupleU8OptionU8.call () (hex n) = ok (some d) ∧ d.val = n := by
  have ten : ∀ n < 10, (hex n).val = 48 + n := by decide +kernel
  have more : ∀ n < 16, 10 ≤ n → (hex n).val = 87 + n := by decide +kernel
  unfold decode.closure.Insts.CoreOpsFunctionFnTupleU8OptionU8.call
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

private theorem reads (s : Str) (bs : List Std.U8) (i : core.slice.iter.Iter (Std.Array Std.U8 2#usize))
    (yields : (core.iter.traits.iterator.IteratorSliceIter (Std.Array Std.U8 2#usize)).Yields i (bs.map pair))
    (v : alloc.vec.Vec Std.U8) (few : v.val.length + bs.length ≤ Std.Usize.max) :
    ∃ w : alloc.vec.Vec Std.U8, decode_loop i s v = ok (.Owned w) ∧ w.val = v.val ++ bs := by
  induction bs generalizing i v with
  | nil =>
    cases yields with | nil stop =>
    have stop : core.slice.iter.IteratorSliceIter.next _ = _ := stop
    refine ⟨v,?_,by simp⟩
    unfold decode_loop
    rw [loop.eq_def]
    simp [decode_loop.body,stop,core.convert.IntoFrom.into,alloc.borrow.CowASliceVec.Insts.CoreConvertFromVec.from]
  | cons b bs ih =>
    cases yields with | @cons _ j _ _ next rest =>
    have next : core.slice.iter.IteratorSliceIter.next _ = _ := next
    have small : b.val < 256 := b.bv.isLt
    simp only [List.length_cons] at few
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
    obtain ⟨p,push,pv⟩ := Straight.result (alloc.vec.Vec.push_spec v a (by omega))
    obtain ⟨w,run,is⟩ := ih _ rest p (by rw [pv]; simp; omega)
    refine ⟨w,?_,by rw [is,pv]; simp⟩
    have step : decode_loop.body s i v = ok (cont (j,p)) := by
      simp only [decode_loop.body,next,uncurry,bind_ok,first,second,dx,dy,mul,mulw,add,addw,lift,push]
    unfold decode_loop
    rw [loop.eq_def]
    simp only [step,bind_ok]
    exact run

private theorem plain (s : Str) (h : (Slice.val s).head? ≠ some 0#u8) : decode s = ok (.Borrowed s) := by
  have view : (Array.Insts.CoreSliceSlicePattern Std.U8 1#usize).as_slice (Array.make 1#usize [0#u8]) =
    ok (Array.to_slice (Array.make 1#usize [0#u8])) := rfl
  have no : ¬ (Slice.val s).take 1 = [0#u8] := by
    cases e : Slice.val s with
    | nil => simp
    | cons b bs => rw [e] at h; simpa using h
  have no : ¬ List.take (Array.to_slice (Array.make 1#usize [0#u8])).length (Slice.val s) = (Array.to_slice (Array.make 1#usize [0#u8])).val := no
  unfold decode
  refine (Straight.pass (x := (s : Slice Std.U8)) rfl _).trans ?_
  refine (Straight.pass ((core.slice.Slice.strip_prefix_u8 _ (s : Slice Std.U8) _ _ view).trans (congrArg ok (ite_eq_right no))) _).trans ?_
  rfl

private theorem hidden (s : Str) (bs : List Std.U8) (is : Slice.val s = 0#u8 :: bs.flatMap fun b => (pair b).val)
    (few : bs.length ≤ Std.Usize.max) : ∃ w : alloc.vec.Vec Std.U8, decode s = ok (.Owned w) ∧ w.val = bs := by
  have view : (Array.Insts.CoreSliceSlicePattern Std.U8 1#usize).as_slice (Array.make 1#usize [0#u8]) =
    ok (Array.to_slice (Array.make 1#usize [0#u8])) := rfl
  have yes : List.take (Array.to_slice (Array.make 1#usize [0#u8])).length (Slice.val s) = (Array.to_slice (Array.make 1#usize [0#u8])).val := by
    rw [is]; rfl
  obtain ⟨rest,cut,rv⟩ : ∃ r : Slice Std.U8, (Slice.cutAt s (Array.to_slice (Array.make 1#usize [0#u8])).length).2 = r ∧
      r.val = bs.flatMap fun b => (pair b).val := ⟨_,rfl,by simp only [Slice.cutAt,Slice.from_val,is]; rfl⟩
  have two (bs : List Std.U8) : (bs.flatMap fun b => (pair b).val).length = 2 * bs.length := by
    induction bs with
    | nil => rfl
    | cons b bs ih => rw [List.flatMap_cons,List.length_append,ih,(pair b).property,List.length_cons,Nat.mul_succ,Nat.add_comm]; rfl
  have len : (Slice.len rest).val = 2 * bs.length := by simpa [rv] using two bs
  obtain ⟨m,rem,mv⟩ := Straight.result (Usize.rem_spec (Slice.len rest) (y := 2#usize) (by simp))
  obtain ⟨d,div,-⟩ := Straight.result (Usize.div_spec (Slice.len rest) (y := 2#usize) (by simp))
  have even : (m != 0#usize) = false := by
    rw [bne_eq_false_iff_eq]; apply UScalar.eq_of_val_eq; rw [mv,len]; simp
  let chunks : Slice (Std.Array Std.U8 2#usize) := .from (bs.map pair) (by rw [List.length_map]; exact few)
  have cv : chunks.val = bs.map pair := Slice.from_val ..
  have split_ := core.slice.Slice.as_chunks.exact 2#usize rest chunks (by simp) (by rw [rv,cv,List.flatMap_map])
  have yields := core.iter.traits.iterator.Iterator.Yields.ofSlice chunks 0
  rw [List.drop_zero,cv] at yields
  obtain ⟨w,run,wv⟩ := reads s bs _ yields (alloc.vec.Vec.with_capacity Std.U8 d) (by simpa [alloc.vec.Vec.with_capacity] using few)
  refine ⟨w,?_,by simpa [alloc.vec.Vec.with_capacity] using wv⟩
  unfold decode
  refine (Straight.pass (x := (s : Slice Std.U8)) rfl _).trans ?_
  refine (Straight.pass ((core.slice.Slice.strip_prefix_u8 _ (s : Slice Std.U8) _ _ view).trans (congrArg ok
    ((ite_eq_left yes).trans (congrArg some cut)))) _).trans ?_
  simp only [bind_ok,rem,even,div,split_,uncurry,Bool.false_eq_true,ite_false,
    show SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter chunks = ok ⟨chunks,0⟩ from rfl]
  exact run

/-- Encoding never fails, and decoding the text gives the original bytes, whatever they are. The bound holds for every
Rust slice, which has at most `isize::MAX` bytes. -/
theorem every_name_returns (bytes : Slice Std.U8) (few : 1 + bytes.val.length * 2 ≤ Std.Usize.max) :
    ∃ text, encode bytes = ok text ∧ ∀ s : Str, (Slice.val s).map (·.val) = spelled text →
      ∃ got, decode s = ok got ∧ named got = bytes.val := by
  have code (xs ys : List Std.U8) (h : xs.map (·.val) = ys.map (·.val)) : xs = ys :=
    List.map_injective_iff.mpr (fun _ _ => UScalar.eq_of_val_eq) h
  obtain ⟨t,run,is⟩ := escaped bytes few
  have back (s : Str) (same : (Slice.val s).map (·.val) = octets t) : ∃ got, decode s = ok got ∧ named got = bytes.val := by
    obtain ⟨w,run,wv⟩ := hidden s bytes.val (code _ _ (by rw [same,is]; rfl)) (by omega)
    exact ⟨_,run,wv⟩
  have other : (do let s ← escape bytes; core.convert.IntoFrom.into alloc.borrow.CowAStrString.Insts.CoreConvertFromString s) =
      ok (.Owned t) := Straight.pass run _
  simp only [encode,core.str.converts.from_utf8,bind_ok]
  split
  · next r text ok_ =>
    obtain rfl : bytes = text := by
      split at ok_
      · exact core.result.Result.Ok.inj ok_
      · cases ok_
    have first : core.cmp.PartialEq.ne.trait_default (core.cmp.PartialEqOption (core.cmp.PartialEqShared core.cmp.PartialEqU8))
        bytes.val.head? (some 0#u8) = ok (decide (bytes.val.head? ≠ some 0#u8)) := by
      cases bytes.val.head? <;>
        simp [UScalar.eq_equiv,core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,core.option.PartialEqOption.eq]
    simp only [core.slice.Slice.first,bind_ok,first]
    by_cases nul : bytes.val.head? = some 0#u8
    · simp only [nul,ne_eq,not_true,decide_false,Bool.false_eq_true,ite_false]
      exact ⟨_,other,back⟩
    · simp only [nul,ne_eq,not_false_eq_true,decide_true,ite_true]
      refine ⟨.Borrowed bytes,rfl,fun s same => ?_⟩
      have same := code _ _ same
      exact ⟨_,plain s (by rw [same]; exact nul),same⟩
  · exact ⟨_,other,back⟩

#print axioms every_name_returns
end bald_input_file_name
