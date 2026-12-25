import TraceStore

/-! One row of the joined table. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_sframe TraceRead TraceTable TraceStore
namespace TraceRow
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- Only these two parts differ. -/
structure Else (old new : List Std.U8) (p m q n : Nat) : Prop where
  long : new.length = old.length
  same : ∀ a k, (a+k ≤ p ∨ p+m ≤ a) → (a+k ≤ q ∨ q+n ≤ a) → Stub.field new a k = Stub.field old a k

/-- A part that lies outside the changed bytes. -/
theorem put_other {l : List Std.U8} {a p n : Nat} {xs : List Std.U8} (fit : a+xs.length ≤ l.length) (h : p+n ≤ a ∨ a+xs.length ≤ p) :
    Stub.field (put l a xs) p n = Stub.field l p n := h.elim (put_before fit) (put_behind fit)

theorem field_length {l : List Std.U8} {p n : Nat} (h : p+n ≤ l.length) : (Stub.field l p n).length = n := by simp [Stub.field]; omega

/-- A row from an input: the size of the function, where its steps are, and in version 2 the rest of the row, then the steps. -/
theorem write_input_ok {version front : Nat} {stride p to_ n : Std.Usize} (shape : Shape version stride front) {t t' : Slice Std.U8} {offset : Std.U32} {f : Fde} {input : Slice Std.U8} {be : Bool}
    (room : p.val+32 ≤ Std.Usize.max) (room' : f.at.val+32 ≤ Std.Usize.max) (apart : p.val+stride.val ≤ to_.val) (room2 : to_.val+f.fre_len.val ≤ Std.Usize.max)
    (room3 : f.fres.val+f.fre_len.val ≤ Std.Usize.max) (ran : write_input stride t p (to_,offset) f input be = ok (n,t')) :
    n = f.fre_len ∧ to_.val+n.val ≤ t.val.length ∧ f.fres.val+n.val ≤ input.val.length ∧ f.at.val+sizeAt version+4 ≤ input.val.length ∧
      (version = 2 → f.at.val+20 ≤ input.val.length) ∧
      Else t.val t'.val (p.val+sizeAt version) (stride.val-sizeAt version) to_.val n.val ∧
      Stub.field t'.val (p.val+sizeAt version) 4 = Stub.field input.val (f.at.val+sizeAt version) 4 ∧
      value be (Stub.field t'.val (p.val+sizeAt version+4) 4) = offset.val ∧
      (version = 2 → Stub.field t'.val (p.val+12) 8 = Stub.field input.val (f.at.val+12) 8) ∧
      Stub.field t'.val to_.val n.val = Stub.field input.val f.fres.val n.val := by
  have small : sizeAt version ≤ 8 := by unfold sizeAt; split <;> decide
  unfold write_input at ran
  dsimp only at ran
  obtain ⟨sz,sized,rest⟩ := bound ran
  clear ran; rename' rest => ran
  have v1 := size_field_ok shape room sized
  obtain ⟨isz,isized,rest⟩ := bound ran
  clear ran; rename' rest => ran
  have v2 := size_field_ok shape room' isized
  obtain ⟨i,s3,w3,v3⟩ := Straight.plusSize sz 4#usize (by rw [four]; omega)
  rw [four] at v3
  take ran as s3 w3
  obtain ⟨⟨s,back⟩,lent,rest⟩ := bound ran
  clear ran; rename' rest => ran
  obtain ⟨_,fit1,long1,put1⟩ := borrow_ok lent
  obtain ⟨i1,s4,w4,v4⟩ := Straight.plusSize isz 4#usize (by rw [four]; omega)
  rw [four] at v4
  take ran as s4 w4
  obtain ⟨x1,taken1,rest⟩ := bound ran
  clear ran; rename' rest => ran
  obtain ⟨_,ifit1,is1⟩ := part_ok taken1
  obtain ⟨y1,copied1,rest⟩ := bound ran
  clear ran; rename' rest => ran
  obtain ⟨e1,l1⟩ := copy_ok copied1
  subst e1
  have p1 := put1 y1 (by omega)
  obtain ⟨i2,s5,w5,v5⟩ := Straight.plusSize sz 8#usize (by rw [eight]; omega)
  rw [eight] at v5
  try take ran as s3 w3
  take ran as s5 w5
  obtain ⟨⟨s2,back2⟩,lent2,rest⟩ := bound ran
  clear ran; rename' rest => ran
  obtain ⟨_,fit2,long2,put2⟩ := borrow_ok lent2
  obtain ⟨a,made,rest⟩ := bound ran
  clear ran; rename' rest => ran
  have told := bytes4_ok made
  replace ran := peel (m := lift _) rfl ran
  obtain ⟨y2,copied2,rest⟩ := bound ran
  clear ran; rename' rest => ran
  obtain ⟨e2,l2⟩ := copy_ok copied2
  subst e2
  have la : (Array.to_slice a).val = a.val := by simp [Array.to_slice]
  have p2 := put2 _ (show (Array.to_slice a).val.length = _ by omega)
  have len4 : a.val.length = 4 := by simp
  rw [la] at p2
  have lx1 : y1.val.length = 4 := by omega
  have k1 : (back y1).val.length = t.val.length := by rw [p1]; exact put_length (by omega)
  have k2 : (back2 (Array.to_slice a)).val.length = t.val.length := by rw [p2,put_length (by omega)]; exact k1
  have strides : version = 2 ∧ stride.val = 20 ∨ version = 3 ∧ stride.val = 16 := by
    rcases shape with ⟨e1,e2,_⟩ | ⟨e1,e2,_⟩
    · exact .inl ⟨e1,by rw [e2]; rfl⟩
    · exact .inr ⟨e1,by rw [e2]; rfl⟩
  have sizes : version = 2 ∧ sizeAt version = 4 ∨ version = 3 ∧ sizeAt version = 8 := by
    rcases strides with ⟨e,_⟩ | ⟨e,_⟩ <;> subst e <;> simp [sizeAt]
  obtain ⟨t3,mid,rest⟩ := bound ran
  clear ran; rename' rest => ran
  have third : t3.val.length = t.val.length ∧ (∀ q k, q+k ≤ p.val+sizeAt version+8 ∨ p.val+stride.val ≤ q → Stub.field t3.val q k = Stub.field (back2 (Array.to_slice a)).val q k) ∧
      (version = 2 → f.at.val+20 ≤ input.val.length ∧ Stub.field t3.val (p.val+12) 8 = Stub.field input.val (f.at.val+12) 8) := by
    have fde : bald_sframe.FDE = 20#usize := by unfold bald_sframe.FDE; rfl
    rw [fde] at mid
    rcases shape with ⟨e1,e2,_⟩ | ⟨e1,e2,_⟩ <;> subst e1 e2
    · rw [ite_eq_left rfl] at mid
      obtain ⟨j1,u1,z1,h1⟩ := Straight.plusSize p 12#usize (by rw [twelve]; omega)
      obtain ⟨j2,u2,z2,h2⟩ := Straight.plusSize p 20#usize (by rw [twenty]; omega)
      obtain ⟨j3,u3,z3,h3⟩ := Straight.plusSize f.at 12#usize (by rw [twelve]; omega)
      obtain ⟨j4,u4,z4,h4⟩ := Straight.plusSize f.at 20#usize (by rw [twenty]; omega)
      rw [twelve] at h1 h3; rw [twenty] at h2 h4
      take mid as u1 z1
      take mid as u2 z2
      obtain ⟨⟨s3,back3⟩,lent3,mid⟩ := bound mid
      obtain ⟨_,fit3,long3,put3⟩ := borrow_ok lent3
      take mid as u3 z3
      take mid as u4 z4
      obtain ⟨x3,taken3,mid⟩ := bound mid
      obtain ⟨_,ifit3,is3⟩ := part_ok taken3
      obtain ⟨y3,copied3,mid'⟩ := bound mid
      clear mid
      obtain ⟨e3,l3⟩ := copy_ok copied3
      subst e3
      have p3 := put3 y3 (by omega)
      have is : t3.val = put (back2 (Array.to_slice a)).val j1.val y3.val := by rw [← p3,← ok_inj mid']
      have l : y3.val.length = 8 := by omega
      refine ⟨by rw [is,put_length (by omega)]; exact k2,fun q k h => ?_,fun _ => ?_⟩
      · rw [is]; exact put_other (by omega) (by rw [twenty] at h; rw [show sizeAt 2 = 4 from rfl] at h; omega)
      · refine ⟨by omega,?_⟩
        rw [is,show p.val+12 = j1.val from h1.symm,put_here (by omega) l,is3,h3]; congr 1; omega
    · rw [ite_eq_right (by decide)] at mid
      cases ok_inj mid
      exact ⟨k2,fun _ _ _ => rfl,fun no => by omega⟩
  obtain ⟨k3,out3,in3⟩ := third
  obtain ⟨i3,s6,w6,v6⟩ := Straight.plusSize to_ f.fre_len room2
  take ran as s6 w6
  obtain ⟨⟨s4_,back4⟩,lent4,rest⟩ := bound ran
  clear ran; rename' rest => ran
  obtain ⟨_,fit4,long4,put4⟩ := borrow_ok lent4
  obtain ⟨i4,s7,w7,v7⟩ := Straight.plusSize f.fres f.fre_len room3
  take ran as s7 w7
  obtain ⟨x4,taken4,rest⟩ := bound ran
  clear ran; rename' rest => ran
  obtain ⟨_,ifit4,is4⟩ := part_ok taken4
  obtain ⟨y4,copied4,rest⟩ := bound ran
  clear ran; rename' rest => ran
  obtain ⟨e4,l4⟩ := copy_ok copied4
  subst e4
  have p4 := put4 y4 (by omega)
  have eq := ok_inj ran
  simp only [Prod.mk.injEq] at eq
  obtain ⟨en,et⟩ := eq
  subst en
  have is : t'.val = put t3.val to_.val y4.val := by rw [← et,p4]
  have ly : y4.val.length = f.fre_len.val := by omega
  have out4 : ∀ q k, q+k ≤ to_.val ∨ to_.val+f.fre_len.val ≤ q → Stub.field t'.val q k = Stub.field t3.val q k := by
    intro q k h; rw [is]; exact put_other (by omega) (by omega)
  have out2 : ∀ q k, q+k ≤ i.val ∨ i.val+4 ≤ q → Stub.field (back2 (Array.to_slice a)).val q k = Stub.field (back y1).val q k := by
    intro q k h; rw [p2]; exact put_other (by omega) (by omega)
  have out1 : ∀ q k, q+k ≤ sz.val ∨ sz.val+4 ≤ q → Stub.field (back y1).val q k = Stub.field t.val q k := by
    intro q k h; rw [p1]; exact put_other (by omega) (by omega)
  refine ⟨rfl,by omega,by omega,by omega,fun e => (in3 e).1,⟨by rw [is,put_length (by omega)]; exact k3,fun q k h1 h2 => ?_⟩,?_,?_,?_,?_⟩
  · rw [out4 q k h2,out3 q k (by omega),out2 q k (by omega),out1 q k (by omega)]
  · rw [out4 _ _ (by omega),out3 _ _ (by omega),out2 _ _ (by omega),← v1,p1,put_here (by omega) lx1,is1,v2]; congr 1; omega
  · rw [out4 _ _ (by omega),out3 _ _ (by omega),show p.val+sizeAt version+4 = i.val by omega,p2,put_here (by omega) len4,told]
  · intro two_
    rw [out4 _ _ (by omega)]; exact (in3 two_).2
  · rw [is,put_here (by omega) ly,is4]; congr 1; omega

#print axioms write_input_ok
end TraceRow
