import TraceLoop

/-! The header of the joined table. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_sframe TraceRead TraceSteps TraceTable TraceStore TraceRow
namespace TraceHead
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem update_ok {l l' : Slice Std.U8} {i : Std.Usize} {x : Std.U8} (ran : Slice.update l i x = ok l') :
    i.val < l.val.length ∧ l'.val = put l.val i.val [x] := by
  unfold Slice.update at ran
  split at ran
  · simp at ran
  · rename_i y eq
    have lt : i.val < l.val.length := by
      have := (List.getElem?_eq_some_iff.mp (by simpa using eq)).1; exact this
    refine ⟨lt,?_⟩
    rw [← ok_inj ran]
    simp only [Slice.from_val,put,List.length_singleton]
    rw [List.set_eq_take_append_cons_drop,ite_eq_left lt,List.append_assoc]; rfl

/-- One number of the header. -/
theorem number_ok {stride : Std.Usize} {be : Bool} {it it' : core.array.iter.IntoIter (Std.Usize × Std.U32) 5#usize} {p : Std.Usize} {n : Std.U32} {t : Slice Std.U8} {c}
    (next : core.array.iter.IntoIter.next it = ok (some (p,n),it')) (room : p.val+4 ≤ Std.Usize.max) (ran : header_loop.body stride be it t = ok c) :
    ∃ t' : Slice Std.U8, ∃ xs, c = .cont (it',t') ∧ xs.length = 4 ∧ p.val+4 ≤ t.val.length ∧ t'.val = put t.val p.val xs ∧ value be xs = n.val := by
  unfold header_loop.body at ran
  replace ran := peel next ran
  dsimp only at ran
  obtain ⟨q,s1,w1,v1⟩ := Straight.plusSize p 4#usize (by rw [four]; omega)
  rw [four] at v1
  take ran as s1 w1
  obtain ⟨⟨s,back⟩,lent,rest⟩ := bound ran
  clear ran; rename' rest => ran
  obtain ⟨_,fit,long,puts⟩ := borrow_ok lent
  obtain ⟨a,made,rest⟩ := bound ran
  clear ran; rename' rest => ran
  have told : value be a.val = n.val := by
    refine bytes4_ok (v := n) (be := be) ?_
    unfold header.closure.Insts.CoreOpsFunctionFnTupleU32ArrayU84.call at made
    unfold bytes4
    exact made
  replace ran := peel (m := lift _) rfl ran
  obtain ⟨y,copied,rest⟩ := bound ran
  clear ran; rename' rest => ran
  obtain ⟨is,_⟩ := copy_ok copied
  subst is
  have la : (Array.to_slice a).val = a.val := by simp [Array.to_slice]
  have len : a.val.length = 4 := by simp
  exact ⟨_,a.val,(ok_inj ran).symm,len,by omega,by rw [puts _ (by rw [la]; omega),la],told⟩

/-- One round of the loop over the numbers, given what is left. -/
theorem step_ok {stride : Std.Usize} {be : Bool} {p : Std.Usize} {n : Std.U32} {xs : List (Std.Usize × Std.U32)} {t t' : Slice Std.U8} (room : p.val+4 ≤ Std.Usize.max)
    (ran : loop (fun (x : core.array.iter.IntoIter (Std.Usize × Std.U32) 5#usize × Slice Std.U8) => header_loop.body stride be x.1 x.2) (⟨(p,n)::xs⟩,t) = ok t') :
    ∃ t1 : Slice Std.U8, loop (fun (x : core.array.iter.IntoIter (Std.Usize × Std.U32) 5#usize × Slice Std.U8) => header_loop.body stride be x.1 x.2) (⟨xs⟩,t1) = ok t' ∧
      p.val+4 ≤ t.val.length ∧ t1.val.length = t.val.length ∧ value be (Stub.field t1.val p.val 4) = n.val ∧
      ∀ q k, q+k ≤ p.val ∨ p.val+4 ≤ q → Stub.field t1.val q k = Stub.field t.val q k := by
  rcases round ran with body | ⟨z,body,rest⟩ <;> obtain ⟨t1,ys,is,len,fit,puts,told⟩ := number_ok (it := ⟨(p,n)::xs⟩) (it' := ⟨xs⟩) rfl room body
  · cases is
  · cases is
    exact ⟨t1,rest,fit,by rw [puts]; exact put_length (by omega),by rw [puts,put_here (by omega) len]; exact told,
      fun q k h => by rw [puts]; exact put_other (by omega) (by omega)⟩

/-- The five numbers of the header. -/
theorem numbers_ok {stride : Std.Usize} {be : Bool} {a b c d e : Std.U32} {t t' : Slice Std.U8}
    (ran : header_loop stride ⟨[(8#usize,a),(12#usize,b),(16#usize,c),(20#usize,d),(24#usize,e)]⟩ t be = ok t') :
    28 ≤ t.val.length ∧ t'.val.length = t.val.length ∧ (∀ q k, q+k ≤ 8 → Stub.field t'.val q k = Stub.field t.val q k) ∧
      value be (Stub.field t'.val 8 4) = a.val ∧ value be (Stub.field t'.val 12 4) = b.val ∧ value be (Stub.field t'.val 16 4) = c.val ∧
      value be (Stub.field t'.val 20 4) = d.val ∧ value be (Stub.field t'.val 24 4) = e.val := by
  unfold header_loop at ran
  have p8 : (8#usize : Std.Usize).val = 8 := rfl
  have p12 : (12#usize : Std.Usize).val = 12 := rfl
  have p16 : (16#usize : Std.Usize).val = 16 := rfl
  have p20 : (20#usize : Std.Usize).val = 20 := rfl
  have p24 : (24#usize : Std.Usize).val = 24 := rfl
  obtain ⟨t1,ran,f1,l1,v1,o1⟩ := step_ok (by scalar_tac) ran
  obtain ⟨t2,ran,f2,l2,v2,o2⟩ := step_ok (by scalar_tac) ran
  obtain ⟨t3,ran,f3,l3,v3,o3⟩ := step_ok (by scalar_tac) ran
  obtain ⟨t4,ran,f4,l4,v4,o4⟩ := step_ok (by scalar_tac) ran
  obtain ⟨t5,ran,f5,l5,v5,o5⟩ := step_ok (by scalar_tac) ran
  have body : header_loop.body stride be ⟨[]⟩ t5 = ok (.done t5) := by
    unfold header_loop.body
    rw [show core.array.iter.IntoIter.next (⟨[]⟩ : core.array.iter.IntoIter (Std.Usize × Std.U32) 5#usize) = ok (none,⟨[]⟩) from rfl,bind_ok]; rfl
  rw [LoopRounds.last body] at ran
  cases ok_inj ran
  rw [p8] at v1 o1; rw [p12] at v2 o2; rw [p16] at v3 o3; rw [p20] at v4 o4; rw [p24] at v5 o5 f5
  refine ⟨by omega,by omega,fun q k h => ?_,?_,?_,?_,?_,v5⟩
  · rw [o5 q k (by omega),o4 q k (by omega),o3 q k (by omega),o2 q k (by omega),o1 q k (by omega)]
  · rw [o5 8 4 (by omega),o4 8 4 (by omega),o3 8 4 (by omega),o2 8 4 (by omega)]; exact v1
  · rw [o5 12 4 (by omega),o4 12 4 (by omega),o3 12 4 (by omega)]; exact v2
  · rw [o5 16 4 (by omega),o4 16 4 (by omega)]; exact v3
  · rw [o5 20 4 (by omega)]; exact v4

/-- The flags of the header: version 3 counts from the field, and only version 2 says that all functions have a frame pointer. -/
def flags (version : Nat) (pointers : Bool) : Nat := if version = 3 then 4 else if pointers then 3 else 1

theorem header_ok {version front : Nat} {stride : Std.Usize} (shape : Shape version stride front) {be : Bool} {abi : Array Std.U8 3#usize} {pointers : Bool} {fdes steps bytes : Std.U32}
    {t t' : Slice Std.U8} (few : fdes.val*stride.val < 2^32) (ran : header stride t be abi pointers (fdes,steps,bytes) = ok t') :
    28 ≤ t.val.length ∧ t'.val.length = t.val.length ∧ value be (Stub.field t'.val 0 2) = 0xdee2 ∧ (∃ x : Std.U8, x.val = version ∧ Stub.field t'.val 2 1 = [x]) ∧
      (∃ x : Std.U8, x.val = flags version pointers ∧ Stub.field t'.val 3 1 = [x]) ∧ Stub.field t'.val 4 3 = abi.val ∧ Stub.field t'.val 7 1 = [0#u8] ∧
      value be (Stub.field t'.val 8 4) = fdes.val ∧ value be (Stub.field t'.val 12 4) = steps.val ∧ value be (Stub.field t'.val 16 4) = bytes.val ∧
      value be (Stub.field t'.val 20 4) = 0 ∧ value be (Stub.field t'.val 24 4) = fdes.val*stride.val := by
  unfold header at ran
  obtain ⟨magic,made,rest⟩ := bound ran
  clear ran; rename' rest => ran
  have told : value be magic.val = 0xdee2 := by
    have := bytes2_ok (v := MAGIC) (be := be) (a := magic) (by unfold bytes2; exact made)
    rw [this]; unfold MAGIC; rfl
  obtain ⟨⟨s,back⟩,lent,rest⟩ := bound ran
  clear ran; rename' rest => ran
  obtain ⟨fit1,long1,puts1⟩ := borrow_to_ok lent
  rw [two] at fit1 long1 puts1
  replace ran := peel (m := lift _) rfl ran
  obtain ⟨y,copied,rest⟩ := bound ran
  clear ran; rename' rest => ran
  obtain ⟨is,_⟩ := copy_ok copied
  subst is
  have la : (Array.to_slice magic).val = magic.val := by simp [Array.to_slice]
  have len1 : magic.val.length = 2 := by simp
  have p1 := puts1 (Array.to_slice magic) (by rw [la]; exact len1)
  rw [la] at p1
  obtain ⟨⟨t2,ver,flag⟩,choose_,rest⟩ := bound ran
  clear ran; rename' rest => ran
  have chosen : t2 = back (Array.to_slice magic) ∧ ver.val = version ∧ flag.val = flags version pointers := by
    rw [v3_index] at choose_
    rcases shape with ⟨e1,e2,_⟩ | ⟨e1,e2,_⟩ <;> subst e1 e2
    · rw [ite_eq_right (by decide)] at choose_
      cases pointers <;> simp [lift] at choose_ <;> obtain ⟨h1,h2,h3⟩ := choose_ <;> subst h1 h2 h3 <;> refine ⟨rfl,?_,?_⟩
      all_goals first
        | (unfold VERSION_2; rfl)
        | (unfold F_FDE_SORTED F_FRAME_POINTER; decide)
        | (unfold F_FDE_SORTED; decide)
    · rw [ite_eq_left rfl] at choose_
      have h := ok_inj choose_
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1,h2,h3⟩ := h
      subst h1 h2 h3
      exact ⟨rfl,by unfold VERSION_3; rfl,by unfold F_FUNC_START_PCREL; rfl⟩
  obtain ⟨e,isVer,isFlag⟩ := chosen
  subst e
  obtain ⟨t3,up3,rest⟩ := bound ran
  clear ran; rename' rest => ran
  obtain ⟨fit3,p3⟩ := update_ok up3
  obtain ⟨t4,up4,rest⟩ := bound ran
  clear ran; rename' rest => ran
  obtain ⟨fit4,p4⟩ := update_ok up4
  obtain ⟨⟨s5,back5⟩,lent5,rest⟩ := bound ran
  clear ran; rename' rest => ran
  obtain ⟨_,fit5,long5,puts5⟩ := borrow_ok lent5
  replace ran := peel (m := lift _) rfl ran
  obtain ⟨y5,copied5,rest⟩ := bound ran
  clear ran; rename' rest => ran
  obtain ⟨is5,_⟩ := copy_ok copied5
  subst is5
  have la5 : (Array.to_slice abi).val = abi.val := by simp [Array.to_slice]
  have len5 : abi.val.length = 3 := by simp
  have seven : (7#usize : Std.Usize).val = 7 := rfl
  have three : (3#usize : Std.Usize).val = 3 := rfl
  rw [four,seven] at long5 puts5
  rw [seven] at fit5
  rw [two] at p3 fit3; rw [three] at p4 fit4
  have p5 := puts5 (Array.to_slice abi) (by rw [la5]; exact len5)
  rw [la5] at p5
  obtain ⟨t6,up6,rest⟩ := bound ran
  clear ran; rename' rest => ran
  obtain ⟨fit6,p6⟩ := update_ok up6
  rw [seven] at p6 fit6
  replace ran := peel (m := lift _) rfl ran
  have cast : (UScalar.cast .U32 stride).val = stride.val := by
    rcases shape with ⟨_,e,_⟩ | ⟨_,e,_⟩ <;> subst e <;> rw [UScalar.cast_val_eq] <;> rfl
  obtain ⟨total,s1,w1,v1⟩ := Straight.times32 fdes (UScalar.cast .U32 stride) (by rw [cast]; scalar_tac)
  rw [cast] at v1
  take ran as s1 w1
  replace ran := peel (show core.array.iter.IntoIter.into_iter _ = ok _ from rfl) ran
  obtain ⟨n1,n2,n3,n4,n5,n6,n7,n8⟩ := numbers_ok ran
  have l1 : (back (Array.to_slice magic)).val.length = t.val.length := by rw [p1,put_length (by omega)]
  have l3 : t3.val.length = t.val.length := by rw [p3,put_length (by show _+1 ≤ _; omega)]; exact l1
  have l4 : t4.val.length = t.val.length := by rw [p4,put_length (by show _+1 ≤ _; omega)]; exact l3
  have fit5 : 4+abi.val.length ≤ t4.val.length := by rw [len5]; exact fit5
  have l5 : (back5 (Array.to_slice abi)).val.length = t.val.length := by rw [p5,put_length fit5]; exact l4
  have l6 : t6.val.length = t.val.length := by rw [p6,put_length (by show _+1 ≤ _; omega)]; exact l5
  have o3 : ∀ q k, q+k ≤ 2 ∨ 3 ≤ q → Stub.field t3.val q k = Stub.field (back (Array.to_slice magic)).val q k := by
    intro q k h; rw [p3]; exact put_other (by show _+1 ≤ _; omega) (by simpa using h)
  have o4 : ∀ q k, q+k ≤ 3 ∨ 4 ≤ q → Stub.field t4.val q k = Stub.field t3.val q k := by
    intro q k h; rw [p4]; exact put_other (by show _+1 ≤ _; omega) (by simpa using h)
  have o5 : ∀ q k, q+k ≤ 4 ∨ 7 ≤ q → Stub.field (back5 (Array.to_slice abi)).val q k = Stub.field t4.val q k := by
    intro q k h; rw [p5]; exact put_other fit5 (by rw [len5]; exact h)
  have o6 : ∀ q k, q+k ≤ 7 ∨ 8 ≤ q → Stub.field t6.val q k = Stub.field (back5 (Array.to_slice abi)).val q k := by
    intro q k h; rw [p6]; exact put_other (by show _+1 ≤ _; omega) (by simpa using h)
  refine ⟨by omega,by omega,?_,⟨ver,isVer,?_⟩,⟨flag,isFlag,?_⟩,?_,?_,n4,n5,n6,n7,by rw [n8]; exact v1⟩
  · rw [n3 0 2 (by omega),o6 0 2 (by omega),o5 0 2 (by omega),o4 0 2 (by omega),o3 0 2 (by omega),p1,put_here (by omega) len1]; exact told
  · rw [n3 2 1 (by omega),o6 2 1 (by omega),o5 2 1 (by omega),o4 2 1 (by omega),p3,put_here (n := 1) (by show _+1 ≤ _; omega) rfl]
  · rw [n3 3 1 (by omega),o6 3 1 (by omega),o5 3 1 (by omega),p4,put_here (n := 1) (by show _+1 ≤ _; omega) rfl]
  · rw [n3 4 3 (by omega),o6 4 3 (by omega),p5,put_here fit5 len5]
  · rw [n3 7 1 (by omega),p6,put_here (n := 1) (by show _+1 ≤ _; omega) rfl]

#print axioms header_ok
end TraceHead
