import GotRight

/-! Whether Bald relaxes a use of the GOT depends on the input only, not on what the section around the instruction holds by then. So if it does for one section, it does for each
that still has the instruction, and it changes nothing else. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace GotWritten
open SystemLink SystemLink.Meaning SystemLink.Stages Got.Forms Got.Rewrite
variable {σ : Type} [Foreign σ] [ForeignCalls σ] {s t : Slice Std.U8} {i : ApplyInput (σ := σ)}

/-- A number in the field, and the bytes before it as the rewrite leaves them. -/
theorem Same.numbered {y x : Slice Std.U8} {off n : Nat} (h : Same s y off n) (v : Std.U32) (is : x.val = y.val.setSlice! off (Apply.little 4 v.val)) : Same s x off n := by
  intro j out
  rw [is,Apply.edited,ite_eq_right (by rw [Apply.little_length]; omega)]
  exact h j out

theorem Same.wider {off n m : Nat} (h : Same s t off n) (le : n ≤ m) : Same s t off m := fun j out => h j (by omega)

/-- `write32_at_off`, as a run. -/
theorem number_goes {dst y : Slice Std.U8} {off : Std.Usize} {plan : bald_x86_got_relax.Immediate} (one : bald_x86_got_relax.rewrite_immediate dst off plan.kind plan.relaxation = ok y)
    (room : off.val+4 ≤ y.val.length) : ∃ t : Slice Std.U8, (do
      let (value,dst1) ← bald_x86_got_relax.Immediate.rewrite plan dst off
      let dst2 ← bald_output_apply_util.write32_at_off dst1 off value
      ok (true,dst2) : Std.Result (Bool × Slice Std.U8)) = ok (true,t) ∧ t.val = y.val.setSlice! off.val (Apply.little 4 plan.value.val) := by
  obtain ⟨u,run,is⟩ := Apply.write32 y off plan.value room
  exact ⟨u,by simp only [bald_x86_got_relax.Immediate.rewrite,one,run,bind_ok,bind_tc_ok,uncurry],is⟩

theorem goes {s₀ t₀ : Slice Std.U8} (first : Apply.Relaxed s₀ i true t₀) (room₀ : i.off.val+4 ≤ s₀.val.length) (flat : i.rela.r_offset.val = i.off.val)
    (map : ∀ b, i.rtype.val = 43 → old i 3 = some b → b < 128) (fresh : Apply.Fresh s i (reach i.rtype.val)) (room : i.off.val+4 ≤ s.val.length) :
    ∃ t, Apply.Relaxed s i true t ∧ t.val.length = s.val.length ∧ Same s t i.off.val (reach i.rtype.val) := by
  obtain ⟨flags,kind,imm,known,chosen,prefers,run⟩ := first
  suffices h : ∃ t, got.relax s i.off (i.rtype,kind) (Apply.pic i,imm) (i.layout.x86_call_nop.byte,i.layout.x86_call_nop.suffix) (i.symbol,i.addend,i.place) = ok (true,t) ∧
      t.val.length = s.val.length ∧ Same s t i.off.val (reach i.rtype.val) by
    obtain ⟨t,run,rest⟩ := h
    exact ⟨t,⟨flags,kind,imm,known,chosen,prefers,run⟩,rest⟩
  have some_ : kind ≠ .Slot := by
    rintro rfl
    simp only [got.relax,uncurry] at run
    cases ParseRun.same run
  have start : 2 ≤ i.off.val := by rw [← flat]; exact (classified chosen some_).2.1
  have two := reach_two i.rtype.val
  have dist : Apply.Is (core.num.I64.wrapping_sub (core.num.I64.wrapping_add i.symbol i.addend) i.place) _ := Apply.Is.self _
  -- A number in place of the address.
  have number : ∀ {q : bald_x86_got_relax.Prefix} {dst : Slice Std.U8}, Operand kind → Got.Range.promise i.rtype.val = some q →
      dst.val.length = s.val.length → (∀ k, k+2 ≠ i.off.val → dst.val[k]? = s.val[k]?) →
      (kind = .RelaxAluToImmediate ∨ kind = .RelaxAlu32ToImmediate → dst.val[i.off.val-2]? = s.val[i.off.val-2]?) →
      ∃ y, bald_x86_got_relax.rewrite_immediate dst i.off kind q = ok y ∧ y.val.length = s.val.length ∧ Same s y i.off.val (reach i.rtype.val) := by
    intro q dst takes typed long same opcode_
    obtain ⟨a,b,c,p,op,m,insn,ia,ib,ic,three,-,-,-,wrote⟩ := rewrites flat room fresh chosen takes typed map long same opcode_
    refine ⟨_,wrote,by split <;> simp [long],fun j out => ?_⟩
    have wide : q ≠ .None → reach i.rtype.val = 3 := by
      intro other
      unfold Got.Range.promise at typed
      split at typed
      · cases typed; exact absurd rfl other
      split at typed
      · next k => simp [reach,k]
      split at typed
      · next k => simp [reach,k]
      · cases typed
    by_cases none_ : q = .None
    · simp only [none_,ite_true,Slice.set_val_eq]
      rw [List.getElem?_set_ne (by omega),List.getElem?_set_ne (by omega)]
      exact same j (by omega)
    · have := ia none_
      have := wide none_
      simp only [none_,ite_false,Slice.set_val_eq]
      rw [List.getElem?_set_ne (by omega),List.getElem?_set_ne (by omega),List.getElem?_set_ne (by have := (three none_).1; omega)]
      exact same j (by omega)
  have written : ∀ (y : Slice Std.U8) (v : Std.U32), y.val.length = s.val.length → Same s y i.off.val (reach i.rtype.val) →
      ∃ t, bald_output_apply_util.write32_at_off y i.off v = ok t ∧ t.val.length = s.val.length ∧ Same s t i.off.val (reach i.rtype.val) := by
    intro y v long same
    obtain ⟨u,run,is⟩ := Apply.write32 y i.off v (by omega)
    exact ⟨u,run,by rw [is,Apply.edited_length,long],same.numbered v is⟩
  have loads : kind = .RelaxMovToLea ∨ kind = .RelaxMov32ToLea → ∃ t, got.relax s i.off (i.rtype,kind) (Apply.pic i,imm) (i.layout.x86_call_nop.byte,i.layout.x86_call_nop.suffix) (i.symbol,i.addend,i.place) = ok (true,t) ∧
      t.val.length = s.val.length ∧ Same s t i.off.val (reach i.rtype.val) := by
    intro mov
    -- Both runs take the same way.
    have way : ∀ s : Slice Std.U8, i.off.val+4 ≤ s.val.length → ∃ dst : Slice Std.U8, dst.val = s.val.setSlice! (i.off.val-2) (Apply.codes [0x8d]) ∧
        got.relax s i.off (i.rtype,kind) (Apply.pic i,imm) (i.layout.x86_call_nop.byte,i.layout.x86_call_nop.suffix) (i.symbol,i.addend,i.place) =
          (if (!decide (Apply.Small 32 (core.num.I64.wrapping_sub (core.num.I64.wrapping_add i.symbol i.addend) i.place).val) || imm && (Got.Range.promise i.rtype.val).isSome) = true then
            got.rewrite_out_of_reach dst i.off i.rtype kind (Apply.pic i,imm) (i.symbol,i.addend,i.place)
          else do
            let dst2 ← bald_output_apply_util.write32_at_off dst i.off (IScalar.hcast .U32 (core.num.I64.wrapping_sub (core.num.I64.wrapping_add i.symbol i.addend) i.place))
            ok (true,dst2)) := by
      intro s room
      obtain ⟨b,sub2,sub2_w,b_is⟩ := Straight.minusSize i.off 2#usize start
      have b_is : b.val = i.off.val-2 := b_is
      obtain ⟨o,back_,cut,_,put⟩ := Apply.index_mut s b (by omega)
      refine ⟨back_ 141#u8,by rw [put,b_is]; rfl,?_⟩
      rcases mov with rfl | rfl <;> simp only [got.relax,sub2,sub2_w,cut,Apply.sap,fallback,lift,bind_ok,bind_tc_ok,uncurry]
    obtain ⟨dst₀,-,way₀⟩ := way s₀ room₀
    obtain ⟨dst,put,way⟩ := way s room
    have long : dst.val.length = s.val.length := by rw [put,Apply.edited_length]
    have lea : Same s dst i.off.val (reach i.rtype.val) := fun j out => by rw [put,Apply.edited,ite_eq_right (by simp [Apply.codes]; omega)]
    rw [way₀] at run
    rw [way]
    split at run
    · next far =>
      rw [ite_eq_left far]
      unfold got.rewrite_out_of_reach at run ⊢
      simp only [decided _ _ _ _ _ _ _ some_,bind_ok,bind_tc_ok,uncurry] at run ⊢
      cases e : Got.Range.settle 0 kind i.rtype.val (Apply.pic i) imm i.symbol.val (Got.Range.distance i.symbol.val i.addend.val i.place.val) with
      | PcRelative =>
        obtain ⟨t,run,rest⟩ := written dst (IScalar.hcast .U32 (core.num.I64.wrapping_sub (core.num.I64.wrapping_add i.symbol i.addend) i.place)) long lea
        exact ⟨t,by simp only [Apply.sap,run,lift,bind_ok,bind_tc_ok],rest⟩
      | Immediate q =>
        obtain ⟨y,one,long',same⟩ := number (q := q) (dst := dst) (by rcases mov with h | h; exacts [.inl h,.inr (.inl h)]) (settled e).1 long
          (fun j other => by rw [put,Apply.edited,ite_eq_right (by simp [Apply.codes]; omega)]) (by intro alu; rcases mov with rfl | rfl <;> rcases alu with h | h <;> cases h)
        obtain ⟨t,go,is⟩ := number_goes (plan := ⟨kind,q,IScalar.hcast .U32 i.symbol⟩) one (by omega)
        exact ⟨t,go,by rw [is,Apply.edited_length,long'],same.numbered _ is⟩
      | Slot =>
        obtain ⟨b,sub2,sub2_w,-⟩ := Straight.minusSize i.off 2#usize start
        simp only [e,sub2,lift,bind_ok,bind_tc_ok] at run
        obtain ⟨u,w,run⟩ := took run
        cases ParseRun.same run
    · next close =>
      rw [ite_eq_right close]
      obtain ⟨t,run,rest⟩ := written dst (IScalar.hcast .U32 (core.num.I64.wrapping_sub (core.num.I64.wrapping_add i.symbol i.addend) i.place)) long lea
      exact ⟨t,by simp only [run,bind_ok],rest⟩
  have arithmetic : kind = .RelaxAluToImmediate ∨ kind = .RelaxAlu32ToImmediate → ∃ t, got.relax s i.off (i.rtype,kind) (Apply.pic i,imm) (i.layout.x86_call_nop.byte,i.layout.x86_call_nop.suffix)
      (i.symbol,i.addend,i.place) = ok (true,t) ∧ t.val.length = s.val.length ∧ Same s t i.off.val (reach i.rtype.val) := by
    intro alu
    obtain ⟨q,-,choice,-,-⟩ := arithmetic_run alu run
    obtain ⟨y,one,long,same⟩ := number (q := q) (dst := s) (.inr (.inr alu)) (settled choice).1 rfl (fun _ _ => rfl) (fun _ => rfl)
    obtain ⟨t,go,is⟩ := number_goes (plan := ⟨kind,q,IScalar.hcast .U32 i.symbol⟩) one (by omega)
    refine ⟨t,?_,by rw [is,Apply.edited_length,long],same.numbered _ is⟩
    rw [← go]
    rcases alu with rfl | rfl <;> simp only [got.relax,decided _ _ _ _ _ _ _ some_,choice,bind_ok,bind_tc_ok,uncurry]
  cases kind with
  | Slot => exact absurd rfl some_
  | RelaxMovToLea => exact loads (.inl rfl)
  | RelaxMov32ToLea => exact loads (.inr rfl)
  | RelaxAluToImmediate => exact arithmetic (.inl rfl)
  | RelaxAlu32ToImmediate => exact arithmetic (.inr rfl)
  | RelaxCallToDirect =>
    cases ParseRun.same ((rfl : got.immediate i flags (Apply.pic i) .RelaxCallToDirect = ok false).symm.trans prefers)
    by_cases fits : Apply.Small 32 (SystemLink.reduce .signed (if i.layout.x86_call_nop.suffix then (core.num.I64.wrapping_sub (core.num.I64.wrapping_add i.symbol i.addend) i.place).val+1 else
        (core.num.I64.wrapping_sub (core.num.I64.wrapping_add i.symbol i.addend) i.place).val))
    case neg =>
      rw [Apply.keep_branch s₀ i.off i.rtype (Apply.pic i) _ _ i.symbol i.addend i.place dist false .RelaxCallToDirect (.inr (.inl ⟨rfl,fits⟩))] at run
      cases ParseRun.same run
    obtain ⟨t,go,is⟩ := Apply.relax_call s i.off i.rtype (Apply.pic i) i.layout.x86_call_nop.byte i.layout.x86_call_nop.suffix i.symbol i.addend i.place dist fits start room
    refine ⟨t,go,by rw [is,Apply.edited_length],fun j out => ?_⟩
    rw [is,Apply.edited,ite_eq_right (by split <;> simp [Apply.little_length] <;> omega)]
  | RelaxJumpToDirect =>
    cases ParseRun.same ((rfl : got.immediate i flags (Apply.pic i) .RelaxJumpToDirect = ok false).symm.trans prefers)
    by_cases fits : Apply.Small 32 (SystemLink.reduce .signed ((core.num.I64.wrapping_sub (core.num.I64.wrapping_add i.symbol i.addend) i.place).val+1))
    case neg =>
      rw [Apply.keep_branch s₀ i.off i.rtype (Apply.pic i) _ _ i.symbol i.addend i.place dist false .RelaxJumpToDirect (.inr (.inr ⟨rfl,fits⟩))] at run
      cases ParseRun.same run
    obtain ⟨t,go,is⟩ := Apply.relax_jump s i.off i.rtype (Apply.pic i) i.layout.x86_call_nop.byte i.layout.x86_call_nop.suffix i.symbol i.addend i.place dist fits start room
    refine ⟨t,go,by rw [is,Apply.edited_length],fun j out => ?_⟩
    rw [is,Apply.edited,ite_eq_right (by simp [Apply.little_length]; omega)]

#print axioms goes
end GotWritten
