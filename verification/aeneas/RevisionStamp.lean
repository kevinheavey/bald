import InputCacheCheck
import LeFields

/-! A cache names the revision of its ledger in 32 bytes: the number, then its complement. The field reads back as
written, and one damaged byte is enough for a reader to reject it. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_input_cache_check
set_option linter.unusedSimpArgs false

abbrev Revision := core.num.nonzero.NonZero Std.U128 core.num.niche_types.NonZeroU128Inner

private def le (v : Std.U128) : List Std.U8 := (core.num.U128.to_le_bytes v).val

private theorem le_length (v : Std.U128) : (le v).length = 16 := by simp [le]

private theorem from_nat (a : Std.Array Std.U8 16#usize) :
    (core.num.U128.from_le_bytes a).bv.toNat = (BitVec.fromLEBytes (List.map U8.bv a.val)).toNat := rfl

private theorem read_le (a : Std.Array Std.U8 16#usize) (v : Std.U128) (h : a.val = le v) :
    core.num.U128.from_le_bytes a = v := by
  have bytes : List.map U8.bv a.val = v.bv.toLEBytes := by
    rw [h,le,core.num.U128.to_le_bytes,Array.from_val,List.map_map]
    exact List.map_id _
  apply UScalar.eq_of_val_eq
  change (core.num.U128.from_le_bytes a).bv.toNat = v.bv.toNat
  rw [from_nat,bytes,BitVec.fromLEBytes_toLEBytes (by decide),BitVec.toNat_cast]

private theorem le_read (a : Std.Array Std.U8 16#usize) : le (core.num.U128.from_le_bytes a) = a.val := by
  have len : a.val.length = 16 := by simp
  simp only [le,core.num.U128.to_le_bytes]
  apply List.ext_getElem
  · simp
  intro i hi hj
  apply UScalar.eq_of_val_eq
  simp only [Array.from_val,List.getElem_map]
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases small : j < 8
  · refine (show _ = _ from BitVec.toLEBytes_getElem_testBit (core.num.U128.from_le_bytes a).bv i j (by simp; omega)
      ⟨small,by show 8 * i + j < 128; omega⟩).trans ?_
    have at_ : (8 * i + j) / 8 = i := by omega
    have in_ : (8 * i + j) % 8 = j := by omega
    rw [BitVec.getElem_eq_testBit_toNat,from_nat,← BitVec.getElem_eq_testBit_toNat _ _ (by simp; omega),
      BitVec.fromLEBytes_getElem]
    simp [at_,in_]
    rfl
  · have big : ∀ x : Std.U8, x.val.testBit j = false := fun x =>
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.bv.isLt (Nat.pow_le_pow_right (by decide) (by omega : 8 ≤ j)))
    rw [big,big]

private theorem le_inj {a b : Std.U128} (h : le a = le b) : a = b :=
  (read_le (core.num.U128.to_le_bytes a) a rfl).symm.trans (read_le _ b h)

private theorem not_inj {a b : Std.U128} (h : ~~~ a = ~~~ b) : a = b := by
  apply (UScalar.eq_equiv_bv_eq _ _).mpr
  have : (~~~ a).bv = (~~~ b).bv := congrArg _ h
  simpa using this

/-- The number that a field stores: 0 when the cache has no ledger. -/
def number (revision : Option Revision) : Std.U128 := (revision.map fun r => r.inner.val).getD 0#u128

private def parse (v : Std.U128) : Option Revision := if h : v.val = 0 then none else some ⟨⟨v,h⟩⟩

private theorem parse_number (revision : Option Revision) : parse (number revision) = revision := by
  rcases revision with _ | ⟨⟨v,h⟩⟩
  · simp [parse,number]
  · exact dite_eq_right h

private theorem same (a : Std.Array Std.U8 16#usize) (s : Slice Std.U8) :
    core.array.equality.ArraySharedSlice.eq core.cmp.PartialEqU8 a s = ok (decide (a.val = s.val)) := by
  unfold core.array.equality.ArraySharedSlice.eq core.array.equality.ArraySlice.eq
  have all : ∀ x y : List Std.U8, x.length = y.length →
      List.allM (fun (p : Std.U8 × Std.U8) => core.cmp.PartialEqU8.eq p.1 p.2) (List.zip x y) = ok (decide (x = y)) := by
    intro x
    induction x with
    | nil => intro y len; cases y <;> [rfl; cases len]
    | cons u x step =>
      intro y len
      rcases y with _ | ⟨v,y⟩
      · simp at len
      · simp only [List.zip_cons_cons,List.allM]
        by_cases e : u = v
        · simp [liftFun2,core.cmp.impls.PartialEqU8.eq,e,step y (by simpa using len)]
        · simp [liftFun2,core.cmp.impls.PartialEqU8.eq,e]; rfl
  split
  · next len => exact all _ _ len
  · next len => simp [show a.val ≠ s.val from fun h => len (congrArg List.length h)]

private theorem read_halves (s : Slice Std.U8) (a : Std.Array Std.U8 16#usize) (b : List Std.U8) (is : s.val = a.val ++ b) :
    read_revision s =
      ok (if le (~~~ core.num.U128.from_le_bytes a) = b then some (parse (core.num.U128.from_le_bytes a)) else none) := by
  have la : a.val.length = 16 := by simp
  obtain ⟨⟨p,q⟩,cut,pv,qv⟩ := Straight.result (core.slice.Slice.split_at.spec s 16#usize (by simp [Slice.length,is]))
  have pa : p.val = a.val := by rw [qv.2.1,is]; exact List.take_left' la
  have qb : q.val = b := by rw [qv.2.2,is]; exact List.drop_left' la
  have cut : core.slice.Slice.split_at_checked s 16#usize = ok (some (p,q)) := by
    simp only [core.slice.Slice.split_at_checked]
    rw [ite_eq_left (by simp [Slice.length,is]),cut]
    simp only [bind_ok,bind_tc_ok]
  have whole : core.array.TryFromArrayCopySlice.try_from 16#usize core.marker.CopyU8 p = ok (.Ok a) := by
    have h : p.length = 16#usize := by simp [Slice.length,pa]
    unfold core.array.TryFromArrayCopySlice.try_from
    refine (dite_eq_left h).trans ?_
    congr 2
    apply Std.Array.ext
    simpa using pa
  have same := same (core.num.U128.to_le_bytes (~~~ core.num.U128.from_le_bytes a)) q
  rw [qb] at same
  unfold read_revision
  simp only [cut,core.option.Try.branch,bind_ok,bind_tc_ok]
  show (do let r ← core.array.TryFromArrayCopySlice.try_from 16#usize core.marker.CopyU8 p; _) = _
  simp only [whole,same,core.option.Try.branch,core.result.Result.ok,lift,bind_ok,bind_tc_ok,core.bool.Bool.then,
    read_revision.closure.Insts.CoreOpsFunctionFnOnceTupleOptionNonZeroU128NonZeroU128Inner.call_once,
    core.num.nonzero.NonZero.new]
  by_cases h : le (~~~ core.num.U128.from_le_bytes a) = b
  · rw [ite_eq_left h,decide_eq_true (show (core.num.U128.to_le_bytes _).val = b from h)]
    by_cases z : (core.num.U128.from_le_bytes a).val = 0 <;> simp [parse,z]
  · rw [ite_eq_right h,decide_eq_false (show ¬ (core.num.U128.to_le_bytes _).val = b from h)]
    simp

private theorem written (revision : Option Revision) : ∃ field, revision_bytes revision = ok field ∧
    field.val = le (number revision) ++ le (~~~ number revision) := by
  have get : (match revision with
      | none => ok 0#u128
      | some value => core.num.nonzero.NonZero.get core.num.nonzero.ZeroablePrimitiveU128 value) = ok (number revision) := by
    rcases revision with _ | r <;> simp [number]
  generalize number revision = v at get ⊢
  have lv := le_length v
  have ln := le_length (~~~ v)
  obtain ⟨⟨low,back⟩,cut,_,len,put⟩ := Straight.result (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
    ⟨16#usize⟩ (Std.Array.repeat 32#usize 0#u8).to_slice (by simp))
  obtain ⟨c,copy,same⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 low
    (core.num.U128.to_le_bytes v).to_slice (by rw [len]; simp))
  subst same
  obtain ⟨half,halfis⟩ : ∃ half, half = Std.Array.from_slice (Std.Array.repeat 32#usize 0#u8) (back (core.num.U128.to_le_bytes v).to_slice) := ⟨_,rfl⟩
  have halfv : half.val = le v ++ List.replicate 16 0#u8 := by
    rw [halfis,Std.Array.from_slice_val _ _ (by rw [put]; simp),put]
    simp [Std.Array.to_slice,List.setSlice!,le]
  obtain ⟨⟨high,back'⟩,cut',_,len',put'⟩ := Straight.result (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec
    ⟨16#usize⟩ half.to_slice (by simp))
  obtain ⟨c,copy',same⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 high
    (core.num.U128.to_le_bytes (~~~ v)).to_slice (by rw [len']; simp))
  subst same
  refine ⟨Std.Array.from_slice half (back' (core.num.U128.to_le_bytes (~~~ v)).to_slice),?_,?_⟩
  · refine (congrArg (fun r => Bind.bind r _) get).trans ?_
    have low : core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8))
        (Std.Array.repeat 32#usize 0#u8) ⟨16#usize⟩ = ok (low,fun o => Std.Array.from_slice (Std.Array.repeat 32#usize 0#u8) (back o)) := by
      unfold core.array.Array.index_mut
      simp only [core.ops.index.IndexMutSlice,core.slice.index.Slice.index_mut,cut,bind_ok,bind_tc_ok]
    have high : core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8))
        half ⟨16#usize⟩ = ok (high,fun o => Std.Array.from_slice half (back' o)) := by
      unfold core.array.Array.index_mut
      simp only [core.ops.index.IndexMutSlice,core.slice.index.Slice.index_mut,cut',bind_ok,bind_tc_ok]
    refine (Straight.pass rfl _).trans ?_
    refine (Straight.pass low _).trans ?_
    refine (Straight.pass rfl _).trans ?_
    refine (Straight.pass rfl _).trans ?_
    refine (Straight.pass copy _).trans ?_
    refine (Straight.pass ((congrArg (fun a => core.array.Array.index_mut _ a _) halfis.symm).trans high) _).trans ?_
    refine (Straight.pass rfl _).trans ?_
    refine (Straight.pass rfl _).trans ?_
    refine (Straight.pass rfl _).trans ?_
    refine (Straight.pass copy' _).trans ?_
    rw [halfis]
  · rw [Std.Array.from_slice_val _ _ (by rw [put']; simp),put']
    have n : (core.num.U128.to_le_bytes (~~~ v)).val.length = 16 := ln
    simp [Std.Array.to_slice,List.setSlice!,le,halfv]

private theorem le_value (v : Std.U128) : Stub.unsigned (le v) = v.val := by
  unfold le
  rw [show (core.num.U128.to_le_bytes v).val = v.bv.toLEBytes.map (@UScalar.mk .U8) by simp [core.num.U128.to_le_bytes]]
  exact LeFields.value (by decide) v.bv

private theorem not_value (v : Std.U128) : (~~~ v).val = 2 ^ 128 - 1 - v.val := by
  change (~~~ v.bv).toNat = _
  rw [BitVec.toNat_not]; rfl

private theorem unsigned_inj : ∀ {a b : List Std.U8}, a.length = b.length → Stub.unsigned a = Stub.unsigned b → a = b
  | [], b, len, _ => (List.length_eq_zero_iff.mp len.symm).symm
  | x :: a, [], len, _ => by simp at len
  | x :: a, y :: b, len, same => by
    have hx : x.val < 256 := x.bv.isLt
    have hy : y.val < 256 := y.bv.isLt
    simp only [Stub.unsigned] at same
    have : x = y := UScalar.eq_of_val_eq (by omega)
    rw [this,unsigned_inj (a := a) (b := b) (by simpa using len) (by omega)]

/-- A field stores the number and its complement. -/
theorem revision_written (revision : Option Revision) : ∃ field, revision_bytes revision = ok field ∧
    Stub.unsigned (field.val.take 16) = (number revision).val ∧ Stub.unsigned (field.val.drop 16) = 2 ^ 128 - 1 - (number revision).val := by
  obtain ⟨field,run,is⟩ := written revision
  refine ⟨field,run,?_,?_⟩
  · rw [is,List.take_left' (le_length _),le_value]
  · rw [is,List.drop_left' (le_length _),le_value,not_value]

/-- What the reader makes of any 32 bytes. -/
theorem revision_exact (s : Slice Std.U8) (len : s.val.length = 32) : ∃ o, read_revision s = ok o ∧
    if Stub.unsigned (s.val.drop 16) = 2 ^ 128 - 1 - Stub.unsigned (s.val.take 16) then
      ∃ r, o = some r ∧ (number r).val = Stub.unsigned (s.val.take 16) else o = none := by
  let a : Std.Array Std.U8 16#usize := .from (s.val.take 16) (by simp [len])
  have av : a.val = s.val.take 16 := by simp [a]
  have v : (core.num.U128.from_le_bytes a).val = Stub.unsigned (s.val.take 16) := by rw [← le_value,le_read,av]
  refine ⟨_,read_halves s a (s.val.drop 16) (by rw [av,List.take_append_drop]),?_⟩
  have means : le (~~~ core.num.U128.from_le_bytes a) = s.val.drop 16 ↔ Stub.unsigned (s.val.drop 16) = 2 ^ 128 - 1 - Stub.unsigned (s.val.take 16) := by
    rw [← v,← not_value,← le_value]
    exact ⟨fun h => by rw [h],fun h => (unsigned_inj (by rw [le_length]; simp [len]) h).symm⟩
  by_cases h : le (~~~ core.num.U128.from_le_bytes a) = s.val.drop 16
  · rw [ite_eq_left (means.mp h),ite_eq_left h]
    refine ⟨_,rfl,?_⟩
    rw [← v]
    by_cases z : (core.num.U128.from_le_bytes a).val = 0 <;> simp [parse,number,z]
  · rw [ite_eq_right (fun x => h (means.mpr x)),ite_eq_right h]

/-- Every revision, and the absence of one, reads back from its field. -/
theorem revision_reads_back (revision : Option Revision) :
    ∃ field, revision_bytes revision = ok field ∧ read_revision field.to_slice = ok (some revision) := by
  obtain ⟨field,run,is⟩ := written revision
  refine ⟨field,run,?_⟩
  have h := read_halves field.to_slice (core.num.U128.to_le_bytes (number revision)) _
    ((Array.val_to_slice field).trans is)
  rw [h,read_le _ (number revision) rfl,ite_eq_left rfl,parse_number]

/-- One damaged byte, wherever it is, makes the reader reject the field. -/
theorem damaged_byte_is_rejected (revision : Option Revision) (field : Std.Array Std.U8 32#usize) (at_ : Nat) (byte : Std.U8)
    (s : Slice Std.U8) (run : revision_bytes revision = ok field) (inside : at_ < 32) (changed : field.val[at_]? ≠ some byte)
    (is : s.val = field.val.set at_ byte) : read_revision s = ok none := by
  obtain ⟨field',run',fv⟩ := written revision
  obtain rfl : field = field' := by simpa [run] using run'
  generalize number revision = v at fv
  have lv := le_length v
  have ln := le_length (~~~ v)
  rw [fv] at is changed
  by_cases first : at_ < 16
  · rw [List.set_append_left _ _ (by omega)] at is
    rw [List.getElem?_append_left (by omega)] at changed
    let a : Std.Array Std.U8 16#usize := .from ((le v).set at_ byte) (by simp [lv])
    have av : a.val = (le v).set at_ byte := by simp [a]
    rw [read_halves s a _ (by rw [is,av]),ite_eq_right]
    intro h
    have : core.num.U128.from_le_bytes a = v := not_inj (le_inj h)
    have back := le_read a
    rw [this,av] at back
    apply changed
    rw [back,List.getElem?_set_self (by omega)]
  · rw [List.set_append_right _ _ (by omega)] at is
    rw [List.getElem?_append_right (by omega)] at changed
    rw [read_halves s (core.num.U128.to_le_bytes v) _ is,read_le _ v rfl,ite_eq_right]
    intro h
    apply changed
    rw [lv] at h ⊢
    rw [h,List.getElem?_set_self (by omega)]

#print axioms revision_written
#print axioms revision_exact
#print axioms revision_reads_back
#print axioms damaged_byte_is_rejected
end bald_input_cache_check
