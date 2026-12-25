import TraceSection
import LeFields

/-! How Bald's code overwrites parts of the joined table. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_sframe TraceRead TraceTable
namespace TraceStore
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

/-- `l` with `xs` from `a` on. -/
def put (l : List Std.U8) (a : Nat) (xs : List Std.U8) : List Std.U8 := l.take a ++ xs ++ l.drop (a+xs.length)

theorem put_length {l : List Std.U8} {a : Nat} {xs : List Std.U8} (fit : a+xs.length ≤ l.length) : (put l a xs).length = l.length := by
  simp [put]; omega

theorem put_before {l : List Std.U8} {a p n : Nat} {xs : List Std.U8} (fit : a+xs.length ≤ l.length) (h : p+n ≤ a) :
    Stub.field (put l a xs) p n = Stub.field l p n := by
  unfold Stub.field put
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_take,List.getElem?_drop,List.getElem?_append,List.length_append,List.length_take]
  split
  · rw [ite_eq_left (by omega),ite_eq_left (by omega),ite_eq_left (by omega)]
  · rfl

theorem put_behind {l : List Std.U8} {a p n : Nat} {xs : List Std.U8} (fit : a+xs.length ≤ l.length) (h : a+xs.length ≤ p) :
    Stub.field (put l a xs) p n = Stub.field l p n := by
  unfold Stub.field put
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_take,List.getElem?_drop,List.getElem?_append,List.length_append,List.length_take]
  split
  · rw [ite_eq_right (by omega)]; congr 1; omega
  · rfl

theorem put_inside {l : List Std.U8} {a p n : Nat} {xs : List Std.U8} (fit : a+xs.length ≤ l.length) (lo : a ≤ p) (hi : p+n ≤ a+xs.length) :
    Stub.field (put l a xs) p n = Stub.field xs (p-a) n := by
  unfold Stub.field put
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_take,List.getElem?_drop,List.getElem?_append,List.length_append,List.length_take]
  split
  · rw [ite_eq_left (by omega),ite_eq_right (by omega)]; congr 1; omega
  · rfl

theorem put_here {l : List Std.U8} {a n : Nat} {xs : List Std.U8} (fit : a+xs.length ≤ l.length) (h : xs.length = n) :
    Stub.field (put l a xs) a n = xs := by
  rw [put_inside fit (Nat.le_refl _) (by omega)]; simp [Stub.field,← h]

/-- What the part of a slice is that code borrows, and what is there after it wrote. -/
theorem borrow_ok {l s : Slice Std.U8} {a b : Std.Usize} {back : Slice Std.U8 → Slice Std.U8}
    (ran : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) l ⟨a,b⟩ = ok (s,back)) :
    a.val ≤ b.val ∧ b.val ≤ l.val.length ∧ s.val.length = b.val-a.val ∧ ∀ x, x.val.length = b.val-a.val → (back x).val = put l.val a.val x.val := by
  simp only [core.slice.index.Slice.index_mut,core.slice.index.SliceIndexRangeUsizeSlice.index_mut] at ran
  split at ran
  · rename_i h
    have h1 : a.val ≤ b.val := by have := h.1; scalar_tac
    have h2 : b.val ≤ l.val.length := by have := h.2; scalar_tac
    have eq := ok_inj ran
    simp only [Prod.mk.injEq] at eq
    refine ⟨h1,h2,by rw [← eq.1]; simp [List.slice]; omega,fun x long => ?_⟩
    rw [← eq.2]
    simp only [Slice.from_val,List.setSlice!,put]
    rw [Nat.min_eq_left (by omega),List.take_length]
  · simp at ran

theorem borrow_to_ok {l s : Slice Std.U8} {b : Std.Usize} {back : Slice Std.U8 → Slice Std.U8}
    (ran : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) l ⟨b⟩ = ok (s,back)) :
    b.val ≤ l.val.length ∧ s.val.length = b.val ∧ ∀ x, x.val.length = b.val → (back x).val = put l.val 0 x.val := by
  simp only [core.slice.index.Slice.index_mut,core.slice.index.SliceIndexRangeToUsizeSlice.index_mut] at ran
  split at ran
  · rename_i h
    have h2 : b.val ≤ l.val.length := by scalar_tac
    have eq := ok_inj ran
    simp only [Prod.mk.injEq] at eq
    refine ⟨h2,by rw [← eq.1]; simp [List.slice]; omega,fun x long => ?_⟩
    rw [← eq.2]
    simp only [Slice.from_val,List.setSlice!,put]
    rw [Nat.min_eq_left (by omega),List.take_length]
  · simp at ran

theorem copy_ok {s x y : Slice Std.U8} (ran : core.slice.Slice.copy_from_slice core.marker.CopyU8 s x = ok y) : y = x ∧ s.val.length = x.val.length := by
  unfold core.slice.Slice.copy_from_slice at ran
  split at ran
  · rename_i h
    exact ⟨(ok_inj ran).symm,by simpa using congrArg (·.val) h⟩
  · simp at ran

theorem part_ok {l s : Slice Std.U8} {a b : Std.Usize}
    (ran : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) l ⟨a,b⟩ = ok s) :
    a.val ≤ b.val ∧ b.val ≤ l.val.length ∧ s.val = Stub.field l.val a.val (b.val-a.val) := by
  simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index] at ran
  split at ran
  · rename_i h
    have h1 : a.val ≤ b.val := by have := h.1; scalar_tac
    have h2 : b.val ≤ l.val.length := by have := h.2; scalar_tac
    cases ok_inj ran
    exact ⟨h1,h2,by simp [List.slice,Stub.field]⟩
  · simp at ran

/-- The number in these bytes, in either order. -/
def value (big : Bool) (xs : List Std.U8) : Nat := Stub.unsigned (if big then xs.reverse else xs)

theorem num_value {r : Reader} {p n : Nat} (fit : p+n ≤ (file r).size) : num r p n = value r.big_endian (Stub.field r.bytes.val p n) := by
  rw [file_size] at fit
  unfold num Relr.Elf.Format.number value
  split
  · rw [file,big_unsigned _ _ _ _ fit]; simp
  · rw [file,LinkFields.number_unsigned _ _ _ fit]

theorem big16 (v : Std.U16) : (core.num.U16.to_be_bytes v).val = (core.num.U16.to_le_bytes v).val.reverse := by
  simp [core.num.U16.to_be_bytes,core.num.U16.to_le_bytes,BitVec.toBEBytes]
theorem big32 (v : Std.U32) : (core.num.U32.to_be_bytes v).val = (core.num.U32.to_le_bytes v).val.reverse := by
  simp [core.num.U32.to_be_bytes,core.num.U32.to_le_bytes,BitVec.toBEBytes]
theorem big64 (v : Std.U64) : (core.num.U64.to_be_bytes v).val = (core.num.U64.to_le_bytes v).val.reverse := by
  simp [core.num.U64.to_be_bytes,core.num.U64.to_le_bytes,BitVec.toBEBytes]

theorem bytes2_ok {v : Std.U16} {be : Bool} {a} (ran : bytes2 v be = ok a) : value be a.val = v.val := by
  unfold bytes2 at ran
  cases be
  · cases ok_inj ran; exact LeFields.value16 v
  · cases ok_inj ran; simp only [value,ite_true,big16,List.reverse_reverse]; exact LeFields.value16 v
theorem bytes4_ok {v : Std.U32} {be : Bool} {a} (ran : bytes4 v be = ok a) : value be a.val = v.val := by
  unfold bytes4 at ran
  cases be
  · cases ok_inj ran; exact LeFields.value32 v
  · cases ok_inj ran; simp only [value,ite_true,big32,List.reverse_reverse]; exact LeFields.value32 v
theorem bytes8_ok {v : Std.U64} {be : Bool} {a} (ran : bytes8 v be = ok a) : value be a.val = v.val := by
  unfold bytes8 at ran
  cases be
  · cases ok_inj ran; exact LeFields.value64 v
  · cases ok_inj ran; simp only [value,ite_true,big64,List.reverse_reverse]; exact LeFields.value64 v

/-- Where a row of the index has the size of its function. -/
def sizeAt (version : Nat) : Nat := if version = 3 then 8 else 4

theorem size_field_ok {version front : Nat} {stride p q : Std.Usize} (shape : Shape version stride front) (room : p.val+32 ≤ Std.Usize.max)
    (ran : size_field stride p = ok q) : q.val = p.val+sizeAt version := by
  unfold size_field at ran
  obtain ⟨a,s1,w1,v1⟩ := Straight.plusSize p 8#usize (by rw [eight]; omega)
  obtain ⟨b,s2,w2,v2⟩ := Straight.plusSize p 4#usize (by rw [four]; omega)
  rcases shape with ⟨e1,e2,_⟩ | ⟨e1,e2,_⟩ <;> subst e1 e2 <;> rw [v3_index] at ran
  · rw [ite_eq_right (by decide)] at ran
    have : b = q := by first | exact ok_inj (s2.symm.trans ran) | exact w2.symm.trans (ok_inj ran)
    rw [← this,v2]; rfl
  · rw [ite_eq_left rfl] at ran
    have : a = q := by first | exact ok_inj (s1.symm.trans ran) | exact w1.symm.trans (ok_inj ran)
    rw [← this,v1]; rfl

/-- The distance from `from_` that this field says. -/
def Says (version : Nat) (be : Bool) (xs : List Std.U8) (from_ to_ : Nat) : Prop :=
  SystemLink.Traces.signed (8*sizeAt version) (value be xs) = (to_ : Int)-from_

theorem write_start_ok {version front : Nat} {stride p : Std.Usize} (shape : Shape version stride front) {t t' : Slice Std.U8} {start base : Std.U64} {be : Bool}
    (room : p.val+32 ≤ Std.Usize.max) (far : start.val < 2^63) (near : base.val+p.val < 2^63) (ran : write_start stride t p start base be = ok (.Ok (),t')) :
    ∃ xs, xs.length = sizeAt version ∧ p.val+xs.length ≤ t.val.length ∧ t'.val = put t.val p.val xs ∧
      Says version be xs (if version = 3 then base.val+p.val else base.val) start.val := by
  unfold write_start at ran
  replace ran := peel (m := lift _) rfl ran
  have minus : ∀ x y : Std.U64, (core.num.U64.wrapping_sub x y).val = (x.val+(2^64-y.val))%2^64 := by
    intro x y; rw [core.num.U64.wrapping_sub_val_eq]; simp only [UScalar.size,UScalarTy.numBits]
  have distance := minus start base
  rcases shape with ⟨e1,e2,_⟩ | ⟨e1,e2,_⟩ <;> subst e1 e2 <;> rw [v3_index] at ran
  · rw [ite_eq_right (by decide)] at ran
    replace ran := peel (m := lift _) rfl ran
    obtain ⟨o,narrow,ran⟩ := bound ran
    cases o with
    | Err e =>
      obtain ⟨_,_,ran⟩ := bound ran
      obtain ⟨_,_,ran⟩ := bound ran
      obtain ⟨_,_,ran⟩ := bound ran
      obtain ⟨_,_,ran⟩ := bound ran
      cases ok_inj ran
    | Ok d =>
    have bounds : d.val = (UScalar.hcast .I64 (core.num.U64.wrapping_sub start base)).val ∧ -2^31 ≤ d.val ∧ d.val < 2^31 := by
      unfold core.convert.num.TryFromI32I64.try_from at narrow
      split at narrow
      · rename_i h
        have v : d.val = (UScalar.hcast .I64 (core.num.U64.wrapping_sub start base)).val := by rw [← core.result.Result.Ok.inj (ok_inj narrow)]; simp
        exact ⟨v,by rw [v]; exact h.1,by rw [v]; exact h.2⟩
      · cases ok_inj narrow
    obtain ⟨same,lo,hi⟩ := bounds
    obtain ⟨b,s1,w1,v1⟩ := Straight.plusSize p 4#usize (by rw [four]; omega)
    rw [four] at v1
    take ran as s1 w1
    obtain ⟨⟨s,back⟩,lent,ran⟩ := bound ran
    obtain ⟨_,fit,long,put_⟩ := borrow_ok lent
    replace ran := peel (m := lift _) rfl ran
    obtain ⟨a,made,ran⟩ := bound ran
    replace ran := peel (m := lift _) rfl ran
    obtain ⟨y,copied,ran⟩ := bound ran
    obtain ⟨is,_⟩ := copy_ok copied
    subst is
    have eq := ok_inj ran
    simp only [Prod.mk.injEq,true_and] at eq
    have len : (Array.to_slice a).val.length = 4 := by simp [Array.to_slice]
    refine ⟨_,len,by omega,by rw [← eq]; exact put_ _ (by omega),?_⟩
    unfold Says
    rw [show (Array.to_slice a).val = a.val by simp [Array.to_slice],bytes4_ok made,ite_eq_right (by decide)]
    have wide : (IScalar.hcast .U32 d).val = (d.val%2^32).toNat := IScalar.hcast_val_eq _ _
    have whole : d.val = (start.val : Int)-base.val := by
      rw [same,UScalar.hcast_val_eq,distance]
      rw [show (2 : Nat)^IScalarTy.I64.numBits = 18446744073709551616 from rfl,Int.bmod_def]
      split <;> omega
    rw [wide,← whole]
    unfold SystemLink.Traces.signed
    simp only [sizeAt]
    split <;> omega
  · rw [ite_eq_left rfl] at ran
    obtain ⟨b,s1,w1,v1⟩ := Straight.plusSize p 8#usize (by rw [eight]; omega)
    rw [eight] at v1
    take ran as s1 w1
    obtain ⟨⟨s,back⟩,lent,ran⟩ := bound ran
    obtain ⟨_,fit,long,put_⟩ := borrow_ok lent
    replace ran := peel (m := lift _) rfl ran
    replace ran := peel (m := lift _) rfl ran
    obtain ⟨a,made,ran⟩ := bound ran
    replace ran := peel (m := lift _) rfl ran
    obtain ⟨y,copied,ran⟩ := bound ran
    obtain ⟨is,_⟩ := copy_ok copied
    subst is
    have eq := ok_inj ran
    simp only [Prod.mk.injEq,true_and] at eq
    have len : (Array.to_slice a).val.length = 8 := by simp [Array.to_slice]
    refine ⟨_,len,by omega,by rw [← eq]; exact put_ _ (by omega),?_⟩
    unfold Says
    rw [show (Array.to_slice a).val = a.val by simp [Array.to_slice],bytes8_ok made]
    rw [ite_eq_left rfl,minus,distance,TraceKeep.size64]
    unfold SystemLink.Traces.signed
    simp only [sizeAt,ite_true]
    split <;> omega

#print axioms write_start_ok
end TraceStore
