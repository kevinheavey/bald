import TraceWrite

/-! Rows for the code that Bald makes itself: the entries of the PLT. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_sframe TraceRead TraceTable TraceStore TraceRow TraceMove TraceWrite
open SystemLink (Machine)
namespace TraceOwn
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem info_width (i : Std.U8) (xs : List Nat) : width (i.val::xs) = match i.val%16 with | 0 => some 1 | 1 => some 2 | 2 => some 4 | _ => none := rfl

theorem byte_in {l xs : List Std.U8} {p n i : Nat} (h : Stub.field l p n = xs) (lt : i < xs.length) : Relr.Elf.bytes (LinkBytes.bytes l) (p+i) = xs[i].val := by
  subst h
  have inside : p+i < l.length := by simp [Stub.field] at lt; omega
  rw [byte_at _ _ inside]
  simp [Stub.field]

/-- Steps that were copied. -/
theorem walk_copied {l xs : List Std.U8} {w count p : Nat} (walk : SystemLink.Traces.stepsEnd (LinkBytes.bytes xs) w xs.length count 0 = some xs.length)
    (h : Stub.field l p xs.length = xs) {stop : Nat} (room : p+xs.length ≤ stop) :
    SystemLink.Traces.stepsEnd (LinkBytes.bytes l) w stop count p = some (p+xs.length) := by
  have := (steps_move (b' := LinkBytes.bytes l) (stop' := stop) count 0 p _ walk (fun i lt => by
    rw [Nat.zero_add] at lt ⊢
    rw [byte_in h lt]
    exact (byte_at _ _ lt).symm) (by omega)).2
  simpa using this

/-- What a row for Bald's own code says. -/
def own (version : Nat) (f : Synthetic) : List Nat := if version = 3 then [f.info.val,0,f.rep.val] else [f.info.val,f.rep.val]

/-- The steps of a row for Bald's own code are whole. -/
structure Proper (version : Nat) (f : Synthetic) : Prop where
  walk : ∃ w, width (own version f) = some w ∧ SystemLink.Traces.stepsEnd (LinkBytes.bytes f.fres.val) w f.fres.val.length (f.fres.val.length/3) 0 = some f.fres.val.length
  few : f.fres.val.length < 65536

theorem len_is (s : Slice Std.U8) : (Slice.len s).val = s.val.length := by simp

theorem third_ok (x : Std.U32) : ∃ z : Std.U32, x / 3#u32 = ok z ∧ z.val = x.val/3 := by
  obtain ⟨z,run,v⟩ := Straight.result (U32.div_spec x (y := 3#u32) (by decide))
  exact ⟨z,run,v⟩

theorem write_synthetic2_ok {m : Machine} {p to_ n : Std.Usize} {t t' : Slice Std.U8} {offset : Std.U32} {f : Synthetic} {be : Bool}
    (order : m.format.big = be) (room : p.val+32 ≤ Std.Usize.max) (apart : p.val+20 ≤ to_.val) (room2 : to_.val+f.fres.val.length+8 ≤ Std.Usize.max) (proper : Proper 2 f)
    (ran : write_synthetic 20#usize t p (to_,offset) f be = ok (n,t')) :
    n.val = f.fres.val.length+0 ∧ to_.val+n.val ≤ t.val.length ∧ Else t.val t'.val (p.val+sizeAt 2) (20-sizeAt 2) to_.val n.val ∧
      value be (Stub.field t'.val (p.val+sizeAt 2+4) 4) = offset.val ∧
      Reads m (file ⟨t',be⟩) 2 p.val to_.val f.size.val (f.fres.val.length/3) (own 2 f) f.fres.val.length ∧
      Stub.field t'.val (to_.val+0) f.fres.val.length = f.fres.val := by
  obtain ⟨⟨wide,isWide,walk⟩,few⟩ := proper
  have shape : Shape 2 20#usize 0 := by unfold Shape; simp
  unfold write_synthetic at ran
  dsimp only at ran
  obtain ⟨sz,sized,rest⟩ := bound ran
  clear ran; rename' rest => ran
  have v0 := size_field_ok shape room sized
  have v0 : sz.val = p.val+4 := v0
  replace ran := peel (m := lift _) rfl ran
  have cast : (UScalar.cast .U32 (Slice.len f.fres)).val = f.fres.val.length := by
    have len : (Slice.len f.fres).val = f.fres.val.length := by simp
    rw [UScalar.cast_val_eq,len]; exact Nat.mod_eq_of_lt (Nat.lt_trans few (by decide))
  obtain ⟨nf,s9,v9⟩ := third_ok (UScalar.cast .U32 (Slice.len f.fres))
  rw [cast] at v9
  replace ran := peel s9 ran
  obtain ⟨i2,s1,w1,v1⟩ := Straight.plusSize sz 4#usize (by rw [four]; omega)
  rw [four] at v1
  take ran as s1 w1
  obtain ⟨⟨x1,back1⟩,lent1,rest⟩ := bound ran
  clear ran; rename' rest => ran
  obtain ⟨_,fit1,long1,put1⟩ := borrow_ok lent1
  obtain ⟨a1,made1,rest⟩ := bound ran
  clear ran; rename' rest => ran
  have told1 := bytes4_ok made1
  replace ran := peel (m := lift _) rfl ran
  have la1 : (Array.to_slice a1).val = a1.val := by simp [Array.to_slice]
  have ln1 : a1.val.length = 4 := by simp
  obtain ⟨y1,copied1,rest⟩ := bound ran
  clear ran; rename' rest => ran
  obtain ⟨e1,l1⟩ := copy_ok copied1
  subst e1
  rw [la1,ln1] at l1
  have p1 := put1 _ (show (Array.to_slice a1).val.length = _ by rw [la1,ln1]; omega)
  rw [la1] at p1
  have k1 : (back1 (Array.to_slice a1)).val.length = t.val.length := by rw [p1,put_length (by omega)]
  have out1 : ∀ q k, q+k ≤ sz.val ∨ sz.val+4 ≤ q → Stub.field (back1 (Array.to_slice a1)).val q k = Stub.field t.val q k := by
    intro q k h; rw [p1]; exact put_other (by omega) (by omega)
  have in1 : Stub.field (back1 (Array.to_slice a1)).val sz.val 4 = a1.val := by rw [p1]; exact put_here (by omega) (by omega)
  obtain ⟨i3,s2,w2,v2⟩ := Straight.plusSize sz 8#usize (by rw [eight]; omega)
  rw [eight] at v2
  try take ran as s1 w1
  take ran as s2 w2
  obtain ⟨⟨x2,back2⟩,lent2,rest⟩ := bound ran
  clear ran; rename' rest => ran
  obtain ⟨_,fit2,long2,put2⟩ := borrow_ok lent2
  obtain ⟨a2,made2,rest⟩ := bound ran
  clear ran; rename' rest => ran
  have told2 := bytes4_ok made2
  replace ran := peel (m := lift _) rfl ran
  have la2 : (Array.to_slice a2).val = a2.val := by simp [Array.to_slice]
  have ln2 : a2.val.length = 4 := by simp
  obtain ⟨y2,copied2,rest⟩ := bound ran
  clear ran; rename' rest => ran
  obtain ⟨e2,l2⟩ := copy_ok copied2
  subst e2
  rw [la2,ln2] at l2
  have p2 := put2 _ (show (Array.to_slice a2).val.length = _ by rw [la2,ln2]; omega)
  rw [la2] at p2
  have k2 : (back2 (Array.to_slice a2)).val.length = t.val.length := by rw [p2,put_length (by omega)]; exact k1
  have out2 : ∀ q k, q+k ≤ i2.val ∨ i2.val+4 ≤ q → Stub.field (back2 (Array.to_slice a2)).val q k = Stub.field (back1 (Array.to_slice a1)).val q k := by
    intro q k h; rw [p2]; exact put_other (by omega) (by omega)
  have in2 : Stub.field (back2 (Array.to_slice a2)).val i2.val 4 = a2.val := by rw [p2]; exact put_here (by omega) (by omega)
  rw [v3_index] at ran
  rw [ite_eq_right (by decide)] at ran
  obtain ⟨j1,s3,w3,v3⟩ := Straight.plusSize p 12#usize (by rw [twelve]; omega)
  rw [twelve] at v3
  obtain ⟨j2,s4,w4,v4⟩ := Straight.plusSize p 16#usize (by rw [sixteen]; omega)
  rw [sixteen] at v4
  take ran as s3 w3
  take ran as s4 w4
  obtain ⟨⟨x3,back3⟩,lent3,rest⟩ := bound ran
  clear ran; rename' rest => ran
  obtain ⟨_,fit3,long3,put3⟩ := borrow_ok lent3
  obtain ⟨a3,made3,rest⟩ := bound ran
  clear ran; rename' rest => ran
  have told3 := bytes4_ok made3
  replace ran := peel (m := lift _) rfl ran
  have la3 : (Array.to_slice a3).val = a3.val := by simp [Array.to_slice]
  have ln3 : a3.val.length = 4 := by simp
  obtain ⟨y3,copied3,rest⟩ := bound ran
  clear ran; rename' rest => ran
  obtain ⟨e3,l3⟩ := copy_ok copied3
  subst e3
  rw [la3,ln3] at l3
  have p3 := put3 _ (show (Array.to_slice a3).val.length = _ by rw [la3,ln3]; omega)
  rw [la3] at p3
  have k3 : (back3 (Array.to_slice a3)).val.length = t.val.length := by rw [p3,put_length (by omega)]; exact k2
  have out3 : ∀ q k, q+k ≤ j1.val ∨ j1.val+4 ≤ q → Stub.field (back3 (Array.to_slice a3)).val q k = Stub.field (back2 (Array.to_slice a2)).val q k := by
    intro q k h; rw [p3]; exact put_other (by omega) (by omega)
  have in3 : Stub.field (back3 (Array.to_slice a3)).val j1.val 4 = a3.val := by rw [p3]; exact put_here (by omega) (by omega)
  rw [show bald_sframe.FDE = 20#usize by unfold bald_sframe.FDE; rfl] at ran
  obtain ⟨j3,s5,w5,v5⟩ := Straight.plusSize p 20#usize (by rw [twenty]; omega)
  rw [twenty] at v5
  try take ran as s4 w4
  try take ran as s4 w4
  take ran as s5 w5
  obtain ⟨⟨x4,back4⟩,lent4,rest⟩ := bound ran
  clear ran; rename' rest => ran
  obtain ⟨_,fit4,long4,put4⟩ := borrow_ok lent4
  replace ran := peel (m := lift _) rfl ran
  have la4 : (Array.to_slice (Array.make 4#usize [ f.info, f.rep, 0#u8, 0#u8 ])).val = (Array.make 4#usize [ f.info, f.rep, 0#u8, 0#u8 ]).val := by simp [Array.to_slice]
  have ln4 : (Array.make 4#usize [ f.info, f.rep, 0#u8, 0#u8 ]).val.length = 4 := by simp
  obtain ⟨y4,copied4,rest⟩ := bound ran
  clear ran; rename' rest => ran
  obtain ⟨e4,l4⟩ := copy_ok copied4
  subst e4
  rw [la4,ln4] at l4
  have p4 := put4 _ (show (Array.to_slice (Array.make 4#usize [ f.info, f.rep, 0#u8, 0#u8 ])).val.length = _ by rw [la4,ln4]; omega)
  rw [la4] at p4
  have k4 : (back4 (Array.to_slice (Array.make 4#usize [ f.info, f.rep, 0#u8, 0#u8 ]))).val.length = t.val.length := by rw [p4,put_length (by omega)]; exact k3
  have out4 : ∀ q k, q+k ≤ j2.val ∨ j2.val+4 ≤ q → Stub.field (back4 (Array.to_slice (Array.make 4#usize [ f.info, f.rep, 0#u8, 0#u8 ]))).val q k = Stub.field (back3 (Array.to_slice a3)).val q k := by
    intro q k h; rw [p4]; exact put_other (by omega) (by omega)
  have in4 : Stub.field (back4 (Array.to_slice (Array.make 4#usize [ f.info, f.rep, 0#u8, 0#u8 ]))).val j2.val 4 = (Array.make 4#usize [ f.info, f.rep, 0#u8, 0#u8 ]).val := by rw [p4]; exact put_here (by omega) (by omega)
  obtain ⟨j4,s6,w6,v6⟩ := Straight.plusSize to_ (Slice.len f.fres) (by rw [len_is]; omega)
  rw [len_is] at v6
  take ran as s6 w6
  obtain ⟨⟨x5,back5⟩,lent5,rest⟩ := bound ran
  clear ran; rename' rest => ran
  obtain ⟨_,fit5,long5,put5⟩ := borrow_ok lent5
  have la5 : f.fres.val = f.fres.val := rfl
  have ln5 : f.fres.val.length = f.fres.val.length := rfl
  obtain ⟨y5,copied5,rest⟩ := bound ran
  clear ran; rename' rest => ran
  obtain ⟨e5,l5⟩ := copy_ok copied5
  subst e5
  rw [la5,ln5] at l5
  have p5 := put5 _ (show f.fres.val.length = _ by rw [la5,ln5]; omega)
  rw [la5] at p5
  have k5 : (back5 f.fres).val.length = t.val.length := by rw [p5,put_length (by omega)]; exact k4
  have out5 : ∀ q k, q+k ≤ to_.val ∨ to_.val+f.fres.val.length ≤ q → Stub.field (back5 f.fres).val q k = Stub.field (back4 (Array.to_slice (Array.make 4#usize [ f.info, f.rep, 0#u8, 0#u8 ]))).val q k := by
    intro q k h; rw [p5]; exact put_other (by omega) (by omega)
  have in5 : Stub.field (back5 f.fres).val to_.val f.fres.val.length = f.fres.val := by rw [p5]; exact put_here (by omega) (by omega)
  have eq := ok_inj ran
  simp only [Prod.mk.injEq] at eq
  obtain ⟨en,et⟩ := eq
  subst en et
  have a2 : Else t.val (back5 f.fres).val (p.val+4) 16 to_.val f.fres.val.length := by
    refine ⟨k5,fun q k h1 h2 => ?_⟩
    rw [out5 q k h2,out4 q k (by omega),out3 q k (by omega),out2 q k (by omega),out1 q k (by omega)]
  have big : (⟨back5 f.fres,be⟩ : Reader).big_endian = be := rfl
  have whole : (file ⟨back5 f.fres,be⟩).size = t.val.length := by rw [file_size]; exact k5
  have offs : value be (Stub.field (back5 f.fres).val (p.val+4+4) 4) = offset.val := by
    rw [out5 _ _ (by omega),out4 _ _ (by omega),out3 _ _ (by omega),show p.val+4+4 = i2.val by omega,in2,told2]
  have sizes : value be (Stub.field (back5 f.fres).val (p.val+4) 4) = f.size.val := by
    rw [out5 _ _ (by omega),out4 _ _ (by omega),out3 _ _ (by omega),out2 _ _ (by omega),← v0,in1,told1]
  have counts : value be (Stub.field (back5 f.fres).val (p.val+12) 4) = f.fres.val.length/3 := by
    rw [out5 _ _ (by omega),out4 _ _ (by omega),← v3,in3,told3,v9]
  have forms : Stub.field (back5 f.fres).val (p.val+16) 4 = [f.info,f.rep,0#u8,0#u8] := by
    rw [out5 _ _ (by omega),← v4,in4]; rfl
  refine ⟨by rw [len_is]; rfl,by rw [len_is]; omega,by rw [len_is]; exact a2,offs,?_,in5⟩
  refine ⟨?_,fun _ => ⟨?_,?_⟩,fun no => absurd no (by decide),wide,isWide,fun stop room => ?_⟩
  · rw [read_num (r := ⟨back5 f.fres,be⟩) order,num_value (by omega)]; exact sizes
  · rw [read_num (r := ⟨back5 f.fres,be⟩) order,num_value (by omega)]; exact counts
  · have one := byte_in (i := 0) forms (by simp)
    have two_ := byte_in (i := 1) forms (by simp)
    have one : Relr.Elf.bytes (file ⟨back5 f.fres,be⟩) (p.val+16) = f.info.val := one
    have two_ : Relr.Elf.bytes (file ⟨back5 f.fres,be⟩) (p.val+17) = f.rep.val := two_
    rw [one,two_]; rfl
  · exact walk_copied walk in5 room

theorem write_synthetic3_ok {m : Machine} {p to_ n : Std.Usize} {t t' : Slice Std.U8} {offset : Std.U32} {f : Synthetic} {be : Bool}
    (order : m.format.big = be) (room : p.val+32 ≤ Std.Usize.max) (apart : p.val+16 ≤ to_.val) (room2 : to_.val+f.fres.val.length+8 ≤ Std.Usize.max) (proper : Proper 3 f)
    (ran : write_synthetic 16#usize t p (to_,offset) f be = ok (n,t')) :
    n.val = f.fres.val.length+5 ∧ to_.val+n.val ≤ t.val.length ∧ Else t.val t'.val (p.val+sizeAt 3) (16-sizeAt 3) to_.val n.val ∧
      value be (Stub.field t'.val (p.val+sizeAt 3+4) 4) = offset.val ∧
      Reads m (file ⟨t',be⟩) 3 p.val to_.val f.size.val (f.fres.val.length/3) (own 3 f) f.fres.val.length ∧
      Stub.field t'.val (to_.val+5) f.fres.val.length = f.fres.val := by
  obtain ⟨⟨wide,isWide,walk⟩,few⟩ := proper
  have shape : Shape 3 16#usize 5 := by unfold Shape; simp
  unfold write_synthetic at ran
  dsimp only at ran
  obtain ⟨sz,sized,rest⟩ := bound ran
  clear ran; rename' rest => ran
  have v0 := size_field_ok shape room sized
  have v0 : sz.val = p.val+8 := v0
  replace ran := peel (m := lift _) rfl ran
  have cast : (UScalar.cast .U32 (Slice.len f.fres)).val = f.fres.val.length := by
    have len : (Slice.len f.fres).val = f.fres.val.length := by simp
    rw [UScalar.cast_val_eq,len]; exact Nat.mod_eq_of_lt (Nat.lt_trans few (by decide))
  obtain ⟨nf,s9,v9⟩ := third_ok (UScalar.cast .U32 (Slice.len f.fres))
  rw [cast] at v9
  replace ran := peel s9 ran
  obtain ⟨i2,s1,w1,v1⟩ := Straight.plusSize sz 4#usize (by rw [four]; omega)
  rw [four] at v1
  take ran as s1 w1
  obtain ⟨⟨x1,back1⟩,lent1,rest⟩ := bound ran
  clear ran; rename' rest => ran
  obtain ⟨_,fit1,long1,put1⟩ := borrow_ok lent1
  obtain ⟨a1,made1,rest⟩ := bound ran
  clear ran; rename' rest => ran
  have told1 := bytes4_ok made1
  replace ran := peel (m := lift _) rfl ran
  have la1 : (Array.to_slice a1).val = a1.val := by simp [Array.to_slice]
  have ln1 : a1.val.length = 4 := by simp
  obtain ⟨y1,copied1,rest⟩ := bound ran
  clear ran; rename' rest => ran
  obtain ⟨e1,l1⟩ := copy_ok copied1
  subst e1
  rw [la1,ln1] at l1
  have p1 := put1 _ (show (Array.to_slice a1).val.length = _ by rw [la1,ln1]; omega)
  rw [la1] at p1
  have k1 : (back1 (Array.to_slice a1)).val.length = t.val.length := by rw [p1,put_length (by omega)]
  have out1 : ∀ q k, q+k ≤ sz.val ∨ sz.val+4 ≤ q → Stub.field (back1 (Array.to_slice a1)).val q k = Stub.field t.val q k := by
    intro q k h; rw [p1]; exact put_other (by omega) (by omega)
  have in1 : Stub.field (back1 (Array.to_slice a1)).val sz.val 4 = a1.val := by rw [p1]; exact put_here (by omega) (by omega)
  obtain ⟨i3,s2,w2,v2⟩ := Straight.plusSize sz 8#usize (by rw [eight]; omega)
  rw [eight] at v2
  try take ran as s1 w1
  take ran as s2 w2
  obtain ⟨⟨x2,back2⟩,lent2,rest⟩ := bound ran
  clear ran; rename' rest => ran
  obtain ⟨_,fit2,long2,put2⟩ := borrow_ok lent2
  obtain ⟨a2,made2,rest⟩ := bound ran
  clear ran; rename' rest => ran
  have told2 := bytes4_ok made2
  replace ran := peel (m := lift _) rfl ran
  have la2 : (Array.to_slice a2).val = a2.val := by simp [Array.to_slice]
  have ln2 : a2.val.length = 4 := by simp
  obtain ⟨y2,copied2,rest⟩ := bound ran
  clear ran; rename' rest => ran
  obtain ⟨e2,l2⟩ := copy_ok copied2
  subst e2
  rw [la2,ln2] at l2
  have p2 := put2 _ (show (Array.to_slice a2).val.length = _ by rw [la2,ln2]; omega)
  rw [la2] at p2
  have k2 : (back2 (Array.to_slice a2)).val.length = t.val.length := by rw [p2,put_length (by omega)]; exact k1
  have out2 : ∀ q k, q+k ≤ i2.val ∨ i2.val+4 ≤ q → Stub.field (back2 (Array.to_slice a2)).val q k = Stub.field (back1 (Array.to_slice a1)).val q k := by
    intro q k h; rw [p2]; exact put_other (by omega) (by omega)
  have in2 : Stub.field (back2 (Array.to_slice a2)).val i2.val 4 = a2.val := by rw [p2]; exact put_here (by omega) (by omega)
  rw [v3_index] at ran
  rw [ite_eq_left rfl,v3_attr] at ran
  obtain ⟨j1,s3,w3,v3⟩ := Straight.plusSize to_ 2#usize (by rw [two]; omega)
  rw [two] at v3
  take ran as s3 w3
  obtain ⟨⟨x3,back3⟩,lent3,rest⟩ := bound ran
  clear ran; rename' rest => ran
  obtain ⟨_,fit3,long3,put3⟩ := borrow_ok lent3
  replace ran := peel (m := lift _) rfl ran
  obtain ⟨a3,made3,rest⟩ := bound ran
  clear ran; rename' rest => ran
  have told3 := bytes2_ok made3
  replace ran := peel (m := lift _) rfl ran
  have la3 : (Array.to_slice a3).val = a3.val := by simp [Array.to_slice]
  have ln3 : a3.val.length = 2 := by simp
  obtain ⟨y3,copied3,rest⟩ := bound ran
  clear ran; rename' rest => ran
  obtain ⟨e3,l3⟩ := copy_ok copied3
  subst e3
  rw [la3,ln3] at l3
  have p3 := put3 _ (show (Array.to_slice a3).val.length = _ by rw [la3,ln3]; omega)
  rw [la3] at p3
  have k3 : (back3 (Array.to_slice a3)).val.length = t.val.length := by rw [p3,put_length (by omega)]; exact k2
  have out3 : ∀ q k, q+k ≤ to_.val ∨ to_.val+2 ≤ q → Stub.field (back3 (Array.to_slice a3)).val q k = Stub.field (back2 (Array.to_slice a2)).val q k := by
    intro q k h; rw [p3]; exact put_other (by omega) (by omega)
  have in3 : Stub.field (back3 (Array.to_slice a3)).val to_.val 2 = a3.val := by rw [p3]; exact put_here (by omega) (by omega)
  obtain ⟨j2,s4,w4,v4⟩ := Straight.plusSize to_ 5#usize (by rw [five]; omega)
  rw [five] at v4
  try take ran as s3 w3
  take ran as s4 w4
  obtain ⟨⟨x4,back4⟩,lent4,rest⟩ := bound ran
  clear ran; rename' rest => ran
  obtain ⟨_,fit4,long4,put4⟩ := borrow_ok lent4
  replace ran := peel (m := lift _) rfl ran
  have la4 : (Array.to_slice (Array.make 3#usize [ f.info, 0#u8, f.rep ])).val = (Array.make 3#usize [ f.info, 0#u8, f.rep ]).val := by simp [Array.to_slice]
  have ln4 : (Array.make 3#usize [ f.info, 0#u8, f.rep ]).val.length = 3 := by simp
  obtain ⟨y4,copied4,rest⟩ := bound ran
  clear ran; rename' rest => ran
  obtain ⟨e4,l4⟩ := copy_ok copied4
  subst e4
  rw [la4,ln4] at l4
  have p4 := put4 _ (show (Array.to_slice (Array.make 3#usize [ f.info, 0#u8, f.rep ])).val.length = _ by rw [la4,ln4]; omega)
  rw [la4] at p4
  have k4 : (back4 (Array.to_slice (Array.make 3#usize [ f.info, 0#u8, f.rep ]))).val.length = t.val.length := by rw [p4,put_length (by omega)]; exact k3
  have out4 : ∀ q k, q+k ≤ j1.val ∨ j1.val+3 ≤ q → Stub.field (back4 (Array.to_slice (Array.make 3#usize [ f.info, 0#u8, f.rep ]))).val q k = Stub.field (back3 (Array.to_slice a3)).val q k := by
    intro q k h; rw [p4]; exact put_other (by omega) (by omega)
  have in4 : Stub.field (back4 (Array.to_slice (Array.make 3#usize [ f.info, 0#u8, f.rep ]))).val j1.val 3 = (Array.make 3#usize [ f.info, 0#u8, f.rep ]).val := by rw [p4]; exact put_here (by omega) (by omega)
  obtain ⟨j3,s5,w5,v5⟩ := Straight.plusSize j2 (Slice.len f.fres) (by rw [len_is]; omega)
  rw [len_is] at v5
  try take ran as s4 w4
  try take ran as s4 w4
  take ran as s5 w5
  obtain ⟨⟨x5,back5⟩,lent5,rest⟩ := bound ran
  clear ran; rename' rest => ran
  obtain ⟨_,fit5,long5,put5⟩ := borrow_ok lent5
  have la5 : f.fres.val = f.fres.val := rfl
  have ln5 : f.fres.val.length = f.fres.val.length := rfl
  obtain ⟨y5,copied5,rest⟩ := bound ran
  clear ran; rename' rest => ran
  obtain ⟨e5,l5⟩ := copy_ok copied5
  subst e5
  rw [la5,ln5] at l5
  have p5 := put5 _ (show f.fres.val.length = _ by rw [la5,ln5]; omega)
  rw [la5] at p5
  have k5 : (back5 f.fres).val.length = t.val.length := by rw [p5,put_length (by omega)]; exact k4
  have out5 : ∀ q k, q+k ≤ j2.val ∨ j2.val+f.fres.val.length ≤ q → Stub.field (back5 f.fres).val q k = Stub.field (back4 (Array.to_slice (Array.make 3#usize [ f.info, 0#u8, f.rep ]))).val q k := by
    intro q k h; rw [p5]; exact put_other (by omega) (by omega)
  have in5 : Stub.field (back5 f.fres).val j2.val f.fres.val.length = f.fres.val := by rw [p5]; exact put_here (by omega) (by omega)
  obtain ⟨j4,s6,w6,v6⟩ := Straight.plusSize 5#usize (Slice.len f.fres) (by rw [len_is,five]; omega)
  rw [len_is,five] at v6
  take ran as s6 w6
  have eq := ok_inj ran
  simp only [Prod.mk.injEq] at eq
  obtain ⟨en,et⟩ := eq
  subst en et
  have pos : j2.val = to_.val+5 := v4
  have a2 : Else t.val (back5 f.fres).val (p.val+8) 8 to_.val (f.fres.val.length+5) := by
    refine ⟨k5,fun q k h1 h2 => ?_⟩
    rw [out5 q k (by omega),out4 q k (by omega),out3 q k (by omega),out2 q k (by omega),out1 q k (by omega)]
  have whole : (file ⟨back5 f.fres,be⟩).size = t.val.length := by rw [file_size]; exact k5
  have offs : value be (Stub.field (back5 f.fres).val (p.val+8+4) 4) = offset.val := by
    rw [out5 _ _ (by omega),out4 _ _ (by omega),out3 _ _ (by omega),show p.val+8+4 = i2.val by omega,in2,told2]
  have sizes : value be (Stub.field (back5 f.fres).val (p.val+8) 4) = f.size.val := by
    rw [out5 _ _ (by omega),out4 _ _ (by omega),out3 _ _ (by omega),out2 _ _ (by omega),← v0,in1,told1]
  have counts : value be (Stub.field (back5 f.fres).val to_.val 2) = f.fres.val.length/3 := by
    rw [out5 _ _ (by omega),out4 _ _ (by omega),in3,told3,UScalar.cast_val_eq,v9]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) few)
  have forms : Stub.field (back5 f.fres).val (to_.val+2) 3 = [f.info,0#u8,f.rep] := by
    rw [out5 _ _ (by omega),← v3,in4]; rfl
  rw [pos] at in5
  have total : j4.val = f.fres.val.length+5 := by omega
  refine ⟨total,by omega,by rw [total]; exact a2,offs,?_,in5⟩
  refine ⟨?_,fun no => absurd no (by decide),fun _ => ⟨?_,?_⟩,wide,isWide,fun stop room => ?_⟩
  · rw [read_num (r := ⟨back5 f.fres,be⟩) order,num_value (by omega)]; exact sizes
  · rw [read_num (r := ⟨back5 f.fres,be⟩) order,num_value (by omega)]; exact counts
  · have one : Relr.Elf.bytes (file ⟨back5 f.fres,be⟩) (to_.val+2) = f.info.val := byte_in (i := 0) forms (by simp)
    have two_ : Relr.Elf.bytes (file ⟨back5 f.fres,be⟩) (to_.val+3) = 0 := byte_in (i := 1) forms (by simp)
    have three_ : Relr.Elf.bytes (file ⟨back5 f.fres,be⟩) (to_.val+4) = f.rep.val := byte_in (i := 2) forms (by simp)
    rw [one,two_,three_]; rfl
  · exact walk_copied walk in5 room

#print axioms write_synthetic2_ok
#print axioms write_synthetic3_ok
end TraceOwn
