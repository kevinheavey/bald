import LeFields
import OutputApplyX8664

/-! A `mov` that loads an address from the GOT is first written as a `lea`. When that may not reach, the slow path commits exactly
the `lea`, or gives back the unchanged `mov` for the displacement of a GOT slot. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64 bald_output_apply_x86_64.bald_x86_got_relax
set_option linter.unusedSimpArgs false
namespace MovFallback

/-- Within a signed 32-bit field. -/
def Near (v : Int) : Prop := -2 ^ 31 ≤ v ∧ v < 2 ^ 31
instance (v : Int) : Decidable (Near v) := inferInstanceAs (Decidable (_ ∧ _))

/-- The displacement, which wraps at 64 bits like the program's own addresses. -/
def distance (s a p : Int) : Int := (s + a - p).bmod (2 ^ 64)

/-- The relocation types in which the assembler vouches for the instruction and its prefix. GOTPCREL is not one of them. -/
def Promised (rtype : Nat) : Prop := rtype = 41 ∨ rtype = 42 ∨ rtype = 43
instance (r : Nat) : Decidable (Promised r) := inferInstanceAs (Decidable (_ ∨ _))

def Moves (kind : GotUse) : Prop := kind = .RelaxMovToLea ∨ kind = .RelaxMov32ToLea

private theorem promised (rtype : Std.U32) : ∃ o, Relaxation.for_relocation rtype = ok o ∧ (o.isSome ↔ Promised rtype.val) := by
  unfold Relaxation.for_relocation
  split
  · exact ⟨_,rfl,iff_of_true rfl (.inl rfl)⟩
  · exact ⟨_,rfl,iff_of_true rfl (.inr (.inl rfl))⟩
  · exact ⟨_,rfl,iff_of_true rfl (.inr (.inr rfl))⟩
  · rename_i a b c
    have a : ¬ rtype.val = 41 := fun e => a ((UScalar.eq_equiv _ _).mpr e)
    have b : ¬ rtype.val = 42 := fun e => b ((UScalar.eq_equiv _ _).mpr e)
    have c : ¬ rtype.val = 43 := fun e => c ((UScalar.eq_equiv _ _).mpr e)
    exact ⟨_,rfl,by simp [Promised,a,b,c]⟩

private theorem checked (d : Std.I64) : ∃ r, bald_output_apply_util.check_i32 d = ok r ∧
    core.result.Result.is_err r = ok (decide (¬ Near d.val)) := by
  unfold bald_output_apply_util.check_i32 bald_arithmetic.signed_word32 core.convert.num.TryFromI32I64.try_from
  by_cases h : Near d.val
  · have h' : -2 ^ 31 ≤ d.val ∧ d.val < 2 ^ 31 := h
    rw [dite_eq_left h']
    simp [h,core.result.Result.ok,core.option.Option.map,core.option.Option.ok_or,core.result.Result.is_err,
      bald_arithmetic.signed_word32.closure.Insts.CoreOpsFunctionFnOnceTupleI32U32.call_once,
      bald_output_apply_util.check_i32.closure.Insts.CoreOpsFunctionFnOnceTupleU32Tuple.call_once]
  · have h' : ¬ (-2 ^ 31 ≤ d.val ∧ d.val < 2 ^ 31) := h
    rw [dite_eq_right h']
    simp [h,core.result.Result.ok,core.option.Option.map,core.option.Option.ok_or,core.result.Result.is_err,
      bald_arithmetic.signed_word32.closure.Insts.CoreOpsFunctionFnOnceTupleI32U32.call_once,
      bald_output_apply_util.check_i32.closure.Insts.CoreOpsFunctionFnOnceTupleU32Tuple.call_once]

/-- The slow path runs exactly when the displacement does not fit, or when an immediate is preferred and allowed. -/
theorem check_exact (d : Std.I64) (rtype : Std.U32) (prefer : Bool) :
    got.needs_mov_fallback d rtype prefer = ok (decide (¬ Near d.val ∨ prefer = true ∧ Promised rtype.val)) := by
  obtain ⟨r,run,is⟩ := checked d
  obtain ⟨o,known,some_⟩ := promised rtype
  unfold got.needs_mov_fallback
  simp only [run,is,known,bind_ok,bind_tc_ok]
  by_cases h : Near d.val <;> cases prefer <;> cases o <;> simp_all

private theorem apart (s a p : Std.I64) :
    (core.num.I64.wrapping_sub (core.num.I64.wrapping_add s a) p).val = distance s.val a.val p.val := by
  have add : (core.num.I64.wrapping_add s a).val = (s.val + a.val).bmod (2 ^ 64) := by
    change (s.bv + a.bv).toInt = _
    rw [BitVec.toInt_add]; rfl
  have sub : ∀ x : Std.I64, (core.num.I64.wrapping_sub x p).val = (x.val - p.val).bmod (2 ^ 64) := by
    intro x
    change (x.bv - p.bv).toInt = _
    rw [BitVec.toInt_sub]; rfl
  rw [sub,add,distance]
  simp

theorem sap_exact (s a p : Std.I64) : ∃ d, got.sap s a p = ok d ∧ d.val = distance s.val a.val p.val :=
  ⟨_,by simp only [got.sap,lift,bind_ok],apart s a p⟩

private theorem near_exact (v : Std.I64) :
    gotpcrel_reach.closure.Insts.CoreOpsFunctionFnTupleI64Bool.call 0#i64 () v = ok (decide (Near v.val)) := by
  have edge : (1#i64 <<< 31#i32 : Result Std.I64) = ok 2147483648#i64 := by rfl
  have edge' : Std.I64.wrapping_shl 1#i64 (IScalar.hcast .U32 31#i32) = 2147483648#i64 := by decide +kernel
  have under : (-. 2147483648#i64 : Result Std.I64) = ok (-2147483648)#i64 := by rfl
  have under' : Std.I64.wrapping_neg 2147483648#i64 = (-2147483648)#i64 := by decide +kernel
  have a : ((-2147483648)#i64 + 0#i64 : Result Std.I64) = ok (-2147483648)#i64 := by rfl
  have a' : Std.I64.wrapping_add (-2147483648)#i64 0#i64 = (-2147483648)#i64 := by decide +kernel
  have b : (2147483648#i64 - 0#i64 : Result Std.I64) = ok 2147483648#i64 := by rfl
  have b' : Std.I64.wrapping_sub 2147483648#i64 0#i64 = 2147483648#i64 := by decide +kernel
  have low : ((-2147483648)#i64 : Std.I64).val = -2 ^ 31 := by decide +kernel
  have high : (2147483648#i64 : Std.I64).val = 2 ^ 31 := by decide +kernel
  unfold gotpcrel_reach.closure.Insts.CoreOpsFunctionFnTupleI64Bool.call
  simp only [edge,edge',under,under',a,a',b,b',lift,bind_ok,bind_tc_ok,IScalar.le_equiv,IScalar.lt_equiv,low,high]
  by_cases h : -2 ^ 31 ≤ v.val <;> simp only [h,Near,ite_true,ite_false,true_and,false_and,decide_false]

private theorem word (s : Std.I64) : ∃ r b, core.convert.num.TryFromU32I64.try_from s = ok r ∧ core.result.Result.is_ok r = ok b := by
  unfold core.convert.num.TryFromU32I64.try_from
  split <;> exact ⟨_,_,rfl,rfl⟩

/-- Without a promise or a reason to prefer the immediate, only the distance decides. -/
theorem direct (kind : GotUse) (rtype : Std.U32) (pic absolute : Bool) (s a p : Std.I64) (moves : Moves kind)
    (plain : ¬ (pic = false ∧ Promised rtype.val ∧ (absolute = true ∨ ¬ Near (distance s.val a.val p.val)))) :
    GotWrite.decide kind rtype pic absolute (s,a,p) =
      ok (if Near (distance s.val a.val p.val) then .PcRelative else .Slot) := by
  obtain ⟨o,known,some_⟩ := promised rtype
  obtain ⟨r,b,run,is⟩ := word s
  have away : GotUse.Insts.CoreCmpPartialEqGotUse.eq kind .Slot = ok false := by
    rcases moves with rfl | rfl <;>
      simp [GotUse.Insts.CoreCmpPartialEqGotUse.eq,Discriminant.read_discriminant,GotUse.read_discriminant]
  unfold GotWrite.decide gotpcrel_reach
  simp only [uncurry,away,lift,bind_ok,bind_tc_ok,near_exact,apart,known]
  generalize distance s.val a.val p.val = d at plain ⊢
  rcases moves with rfl | rfl <;> simp only [run,is,near_exact,bind_ok,bind_tc_ok] <;>
    by_cases h : Near d <;> cases pic <;> cases absolute <;> cases o <;> simp_all

/-- Skipping the slow path commits the plan that it would have made. -/
theorem fast_path_agrees (kind : GotUse) (rtype : Std.U32) (pic absolute : Bool) (s a p d : Std.I64) (moves : Moves kind)
    (is : got.sap s a p = ok d) (fast : got.needs_mov_fallback d rtype (!pic && absolute) = ok false) :
    GotWrite.decide kind rtype pic absolute (s,a,p) = ok .PcRelative := by
  obtain ⟨e,same,val⟩ := sap_exact s a p
  obtain rfl : d = e := by rw [is] at same; simpa using same
  rw [check_exact,val] at fast
  have fast : Near (distance s.val a.val p.val) ∧ (pic = false → absolute = true → ¬ Promised rtype.val) := by
    simpa [not_or] using fast
  rw [direct kind rtype pic absolute s a p moves (by
    rintro ⟨np,pr,ab | far⟩
    · exact fast.2 np ab pr
    · exact far fast.1),ite_eq_left fast.1]

private theorem low_word (d : Std.I64) (near : Near d.val) (l : List Std.U8) (h : l = (core.num.U32.to_le_bytes (IScalar.hcast .U32 d)).val) :
    Stub.signed l = d.val := by
  have v : (IScalar.hcast .U32 d : Std.U32).val = (d.val % 2 ^ 32).toNat := by rw [IScalar.hcast_val_eq]; rfl
  subst h
  obtain ⟨lo,hi⟩ := near
  rw [Stub.signed,LeFields.value32,v]
  split <;> omega

/-- Start from any code with a legacy `mov` whose opcode is already that of a `lea`. In reach, the field holds the displacement and
every byte apart from it and the opcode is as it was. Out of reach, all bytes are those of the `mov`. -/
theorem legacy_exact (original dst : Slice Std.U8) (off : Std.Usize) (rtype : Std.U32) (kind : GotUse) (pic absolute : Bool)
    (s a p : Std.I64) (moves : Moves kind) (legacy : ¬ Promised rtype.val) (two : 2 ≤ off.val)
    (room : off.val + 4 ≤ original.val.length) (load : original.val[off.val - 2]? = some 0x8b#u8)
    (tentative : dst.val = original.val.set (off.val - 2) 0x8d#u8) :
    ∃ out, got.rewrite_out_of_reach dst off rtype kind (pic,absolute) (s,a,p) =
        ok (decide (Near (distance s.val a.val p.val)),out) ∧
      if Near (distance s.val a.val p.val) then
        out.val.length = original.val.length ∧ out.val[off.val - 2]? = some 0x8d#u8 ∧
        Stub.signed (Stub.field out.val off.val 4) = distance s.val a.val p.val ∧
        ∀ i, i ≠ off.val - 2 → (i < off.val ∨ off.val + 4 ≤ i) → out.val[i]? = original.val[i]?
      else out = original := by
  have len : dst.val.length = original.val.length := by rw [tentative,List.length_set]
  have plan := direct kind rtype pic absolute s a p moves (fun h => legacy h.2.1)
  obtain ⟨d,sum,val⟩ := sap_exact s a p
  unfold got.rewrite_out_of_reach
  simp only [plan,bind_ok,bind_tc_ok,sum,lift]
  by_cases near : Near (distance s.val a.val p.val)
  · obtain ⟨n,x,back,r,add,wadd,cut,copy,put,is⟩ := LeFields.put dst off (IScalar.hcast .U32 d) (by omega)
    simp only [near,ite_true,decide_true,bald_output_apply_util.write32_at_off,add,wadd,lift,bind_ok,bind_tc_ok]
    simp only [LeFields.bytes] at copy put
    refine ⟨r,by simp only [uncurry,plan,sum,near,ite_true,cut,copy,put,bind_ok,bind_tc_ok],?_,?_,?_,?_⟩
    · rw [is,LeFields.set_length,len]
    · rw [is,LeFields.set_other _ _ _ _ (by omega) (by omega),tentative,List.getElem?_set_self (by omega)]
    · rw [← val]
      refine low_word d (by rw [val]; exact near) _ ?_
      rw [is,Stub.field]
      have four : (core.num.U32.to_le_bytes (IScalar.hcast .U32 d)).val.length = 4 := by simp
      have fits : min (core.num.U32.to_le_bytes (IScalar.hcast .U32 d)).val.length (dst.val.length - off.val) = 4 := by omega
      simp only [LeFields.set,LeFields.bytes,Array.to_slice,Slice.from_val,List.setSlice!,fits]
      rw [List.append_assoc,List.drop_append_of_le_length (by simp; omega),List.drop_eq_nil_of_le (by simp),List.nil_append,
        List.take_append_of_le_length (by simp),List.take_of_length_le (by simp),List.take_of_length_le (by simp)]
    · intro i other apart_
      rw [is,LeFields.set_other _ _ _ _ (by omega) apart_,tentative,List.getElem?_set_ne (by omega)]
  · obtain ⟨z,sub,wsub,zis⟩ := Straight.minusSize off 2#usize (by change 2 ≤ off.val; exact two)
    have zis : z.val = off.val - 2 := zis
    simp only [near,ite_false,decide_false,sub,wsub,lift,bind_ok,bind_tc_ok]
    have inside : z.val < dst.val.length := by omega
    refine ⟨original,?_,rfl⟩
    have up : Slice.update dst z 139#u8 = ok original := by
      unfold Slice.update
      rw [List.getElem?_eq_getElem inside]
      refine congrArg ok (Slice.ext _ _ ?_)
      rw [Slice.from_val,tentative,zis,List.set_set]
      apply List.ext_getElem?
      intro i
      rw [List.getElem?_set]
      split
      · rename_i same
        subst same
        rw [load,ite_eq_left (by omega)]
      · rfl
    simp only [uncurry,plan,near,ite_false,up,bind_ok,bind_tc_ok]

#print axioms check_exact
#print axioms fast_path_agrees
#print axioms legacy_exact

end MovFallback
