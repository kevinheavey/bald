import ApplyEdit
import ApplyFields
import ApplyTlsForms
import SystemLinkLower

/-! An instruction that reads its operand through the GOT can use the operand
itself when that is close enough. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
set_option linter.unusedSimpArgs false

namespace Apply
variable (s : Slice Std.U8) (off : Std.Usize) (rtype : Std.U32) (pic : Bool) (n : Std.U8) (after : Bool) (v a p : Std.I64)

/-- A load becomes LEA. Only its opcode and its field change. -/
theorem relax_load {kind : bald_x86_got_relax.GotUse} (load : kind = .RelaxMovToLea ∨ kind = .RelaxMov32ToLea) {x : Int}
    (is : Is (core.num.I64.wrapping_sub (core.num.I64.wrapping_add v a) p) x) (fits : Small 32 (SystemLink.reduce .signed x))
    (start : 2 ≤ off.val) (room : off.val + 4 ≤ s.val.length) :
    ∃ t, got.relax s off (rtype, kind) (pic, false) (n, after) (v, a, p) = ok (true, t) ∧
      t.val = (s.val.setSlice! (off.val - 2) (codes [0x8d])).setSlice! off.val (little 4 (CoreLink.Patch.word 4 x)) := by
  obtain ⟨b, sub2, sub2_w, b_is⟩ := Straight.minusSize off 2#usize (by simp; omega)
  simp only [UScalar.ofNatCore_val_eq] at b_is
  obtain ⟨old, back, cut, _, put⟩ := index_mut s b (by omega)
  obtain ⟨t, run, t_is⟩ := write32 (back 141#u8) off (IScalar.hcast .U32 (core.num.I64.wrapping_sub (core.num.I64.wrapping_add v a) p))
    (by rw [put, edited_length]; omega)
  refine ⟨t, ?_, by rw [t_is, put, b_is, is.word32]; rfl⟩
  rw [← is.val] at fits
  rcases load with rfl | rfl <;>
    simp only [got.relax, sub2, sub2_w, cut, sap, got.needs_mov_fallback, check_i32, fits, core.result.Result.is_err, run, lift, bind_ok, bind_tc_ok, uncurry,
      Bool.false_eq_true, ite_true, ite_false]

/-- The six bytes of an indirect call or jump. -/
theorem six (start : 2 ≤ off.val) (room : off.val + 4 ≤ s.val.length) :
    ∃ i j w back, (off - 2#usize = ok i ∧ Std.Usize.wrapping_sub off 2#usize = i) ∧ (off + 4#usize = ok j ∧ Std.Usize.wrapping_add off 4#usize = j) ∧
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s {start := i, «end» := j} = ok (w, back) ∧
      w.val.length = 6 ∧ ∀ t : Slice Std.U8, t.val.length = 6 → (back t).val = s.val.setSlice! (off.val - 2) t.val := by
  have top : s.val.length ≤ Std.Usize.max := s.property
  obtain ⟨i, sub2, sub2_w, i_is⟩ := Straight.minusSize off 2#usize (by simp; omega)
  obtain ⟨j, add4, add4_w, j_is⟩ := Straight.plusSize off 4#usize (by simp; omega)
  simp only [UScalar.ofNatCore_val_eq] at i_is j_is
  have i_le : i.val + 6 = j.val := by omega
  obtain ⟨⟨w, back⟩, cut, _, len, put⟩ := Straight.result
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨i, j⟩ s (show i.val ≤ j.val by omega) (show j.val ≤ s.val.length by omega))
  change w.val.length = j.val - i.val at len
  refine ⟨i, j, w, back, ⟨sub2, sub2_w⟩, ⟨add4, add4_w⟩, cut, by omega, fun t _ => ?_⟩
  rw [put, Slice.setSlice!_val, i_is]

theorem whole (l x : List Std.U8) (same : x.length = l.length) : l.setSlice! 0 x = x := by
  apply List.ext_getElem?; intro k
  rw [edited]; split <;> rename_i h
  · simp
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- An indirect call becomes a direct one and a byte of padding, before the
call or after it. -/
theorem relax_call {x : Int} (is : Is (core.num.I64.wrapping_sub (core.num.I64.wrapping_add v a) p) x)
    (fits : Small 32 (SystemLink.reduce .signed (if after then x + 1 else x)))
    (start : 2 ≤ off.val) (room : off.val + 4 ≤ s.val.length) :
    ∃ t, got.relax s off (rtype, .RelaxCallToDirect) (pic, false) (n, after) (v, a, p) = ok (true, t) ∧
      t.val = s.val.setSlice! (off.val - 2) (if after then [byte 0xe8] ++ little 4 (CoreLink.Patch.word 4 (x + 1)) ++ [n]
        else [n, byte 0xe8] ++ little 4 (CoreLink.Patch.word 4 x)) := by
  obtain ⟨i, j, w, back, ⟨sub2, sub2_w⟩, ⟨add4, add4_w⟩, cut, long, put⟩ := six s off start room
  cases after
  · simp only [Bool.false_eq_true, ite_false] at fits ⊢
    obtain ⟨t1, one, is1⟩ := update w 0#usize n (by simp; omega)
    obtain ⟨t2, two, is2⟩ := update t1 1#usize 232#u8 (by rw [is1, edited_length]; simp; omega)
    obtain ⟨t3, three, is3⟩ := write32 t2 2#usize (IScalar.hcast .U32 (core.num.I64.wrapping_sub (core.num.I64.wrapping_add v a) p))
      (by rw [is2, edited_length, is1, edited_length]; simp; omega)
    have done : t3.val = [n, byte 0xe8] ++ little 4 (CoreLink.Patch.word 4 x) := by
      rw [is3, is2, is1, is.word32]
      simp only [UScalar.ofNatCore_val_eq]
      rw [join _ _ _ 0 1 (by simp), join _ _ _ 0 2 (by simp), whole _ _ (by simp [little_length, long])]; rfl
    refine ⟨_, ?_, by rw [put t3 (by rw [done]; simp [little_length]), done]⟩
    rw [← is.val] at fits
    simp only [got.relax, sap, check_i32, fits, core.result.Result.is_err, sub2, sub2_w, add4, add4_w, cut, one, two, three, lift, bind_ok, bind_tc_ok, uncurry,
      Bool.false_eq_true, ite_true, ite_false]
  · simp only [ite_true] at fits ⊢
    have is' : Is (core.num.I64.wrapping_add (core.num.I64.wrapping_sub (core.num.I64.wrapping_add v a) p) 1#i64) (x + 1) := is.add (Is.self 1#i64)
    obtain ⟨t1, one, is1⟩ := update w 5#usize n (by simp; omega)
    obtain ⟨t2, two, is2⟩ := update t1 0#usize 232#u8 (by rw [is1, edited_length]; simp; omega)
    obtain ⟨t3, three, is3⟩ := write32 t2 1#usize
      (IScalar.hcast .U32 (core.num.I64.wrapping_add (core.num.I64.wrapping_sub (core.num.I64.wrapping_add v a) p) 1#i64))
      (by rw [is2, edited_length, is1, edited_length]; simp; omega)
    have done : t3.val = [byte 0xe8] ++ little 4 (CoreLink.Patch.word 4 (x + 1)) ++ [n] := by
      rw [is3, is2, is1, is'.word32]
      simp only [UScalar.ofNatCore_val_eq]
      rw [join _ _ _ 0 1 (by simp), join_before _ _ _ 0 5 (by simp [little_length]), whole _ _ (by simp [little_length, long])]; rfl
    refine ⟨_, ?_, by rw [put t3 (by rw [done]; simp [little_length]), done]⟩
    rw [← is'.val] at fits
    simp only [got.relax, sap, check_i32, fits, core.result.Result.is_err, sub2, sub2_w, add4, add4_w, cut, one, two, three, lift, bind_ok, bind_tc_ok, uncurry,
      Bool.false_eq_true, ite_true, ite_false]

/-- An indirect jump becomes a direct one with a NOP behind it. -/
theorem relax_jump {x : Int} (is : Is (core.num.I64.wrapping_sub (core.num.I64.wrapping_add v a) p) x)
    (fits : Small 32 (SystemLink.reduce .signed (x + 1))) (start : 2 ≤ off.val) (room : off.val + 4 ≤ s.val.length) :
    ∃ t, got.relax s off (rtype, .RelaxJumpToDirect) (pic, false) (n, after) (v, a, p) = ok (true, t) ∧
      t.val = s.val.setSlice! (off.val - 2) ([byte 0xe9] ++ little 4 (CoreLink.Patch.word 4 (x + 1)) ++ [byte 0x90]) := by
  obtain ⟨i, j, w, back, ⟨sub2, sub2_w⟩, ⟨add4, add4_w⟩, cut, long, put⟩ := six s off start room
  have is' : Is (core.num.I64.wrapping_add (core.num.I64.wrapping_sub (core.num.I64.wrapping_add v a) p) 1#i64) (x + 1) := is.add (Is.self 1#i64)
  obtain ⟨t1, one, is1⟩ := update w 0#usize 233#u8 (by simp; omega)
  obtain ⟨t2, two, is2⟩ := write32 t1 1#usize
    (IScalar.hcast .U32 (core.num.I64.wrapping_add (core.num.I64.wrapping_sub (core.num.I64.wrapping_add v a) p) 1#i64))
    (by rw [is1, edited_length]; simp; omega)
  obtain ⟨t3, three, is3⟩ := update t2 5#usize 144#u8 (by rw [is2, edited_length, is1, edited_length]; simp; omega)
  have done : t3.val = [byte 0xe9] ++ little 4 (CoreLink.Patch.word 4 (x + 1)) ++ [byte 0x90] := by
    rw [is3, is2, is1, is'.word32]
    simp only [UScalar.ofNatCore_val_eq]
    rw [join _ _ _ 0 1 (by simp), join _ _ _ 0 5 (by simp [little_length]), whole _ _ (by simp [little_length, long])]; rfl
  refine ⟨_, ?_, by rw [put t3 (by rw [done]; simp [little_length]), done]⟩
  rw [← is'.val] at fits
  simp only [got.relax, sap, check_i32, fits, core.result.Result.is_err, sub2, sub2_w, add4, add4_w, cut, one, two, three, lift, bind_ok, bind_tc_ok, uncurry,
    Bool.false_eq_true, ite_true, ite_false]

omit pic n after v a p in
/-- The immediate and the instruction that takes it. The bytes of the instruction
are the subject of `Got.Rewrite.rewrite_exact`. -/
theorem relax_immediate {kind : bald_x86_got_relax.GotUse} (alu : kind = .RelaxAluToImmediate ∨ kind = .RelaxAlu32ToImmediate)
    (pic imm : Bool) (nop : Std.U8 × Bool) (address : Std.I64 × Std.I64 × Std.I64) {plan : bald_x86_got_relax.Immediate}
    (choice : bald_x86_got_relax.GotWrite.decide kind rtype pic imm address = ok (.Immediate plan)) {r : Slice Std.U8}
    (edit : bald_x86_got_relax.rewrite_immediate s off plan.kind plan.relaxation = ok r) (room : off.val + 4 ≤ r.val.length) :
    ∃ t, got.relax s off (rtype, kind) (pic, imm) nop address = ok (true, t) ∧
      t.val = r.val.setSlice! off.val (little 4 plan.value.val) := by
  obtain ⟨t, run, is⟩ := write32 r off plan.value room
  refine ⟨t, ?_, is⟩
  rcases alu with rfl | rfl <;>
    simp only [got.relax, choice, bald_x86_got_relax.Immediate.rewrite, edit, run, lift, bind_ok, bind_tc_ok, uncurry]

/-- A load that the LEA does not reach takes the immediate too. -/
theorem relax_load_immediate {kind : bald_x86_got_relax.GotUse} (load : kind = .RelaxMovToLea ∨ kind = .RelaxMov32ToLea) (imm : Bool)
    (away : got.needs_mov_fallback (core.num.I64.wrapping_sub (core.num.I64.wrapping_add v a) p) rtype imm = ok true)
    {plan : bald_x86_got_relax.Immediate} (choice : bald_x86_got_relax.GotWrite.decide kind rtype pic imm (v, a, p) = ok (.Immediate plan))
    (start : 2 ≤ off.val) (room : off.val + 4 ≤ s.val.length) :
    ∃ lea : Slice Std.U8, lea.val = s.val.setSlice! (off.val - 2) (codes [0x8d]) ∧
      ∀ r, bald_x86_got_relax.rewrite_immediate lea off plan.kind plan.relaxation = ok r → r.val.length = s.val.length →
      ∃ t, got.relax s off (rtype, kind) (pic, imm) (n, after) (v, a, p) = ok (true, t) ∧
        t.val = r.val.setSlice! off.val (little 4 plan.value.val) := by
  obtain ⟨b, sub2, sub2_w, b_is⟩ := Straight.minusSize off 2#usize (by simp; omega)
  simp only [UScalar.ofNatCore_val_eq] at b_is
  obtain ⟨old, back, cut, _, put⟩ := index_mut s b (by omega)
  refine ⟨back 141#u8, by rw [put, b_is]; rfl, fun r edit long => ?_⟩
  obtain ⟨t, run, is⟩ := write32 r off plan.value (by omega)
  refine ⟨t, ?_, is⟩
  rcases load with rfl | rfl <;>
    simp only [got.relax, sub2, sub2_w, cut, sap, away, got.rewrite_out_of_reach, choice, bald_x86_got_relax.Immediate.rewrite, edit, run, lift, bind_ok, bind_tc_ok,
      uncurry, ite_true]

/-- Out of reach, a load keeps its slot and its bytes. -/
theorem keep_load {kind : bald_x86_got_relax.GotUse} (load : kind = .RelaxMovToLea ∨ kind = .RelaxMov32ToLea) (imm : Bool)
    (away : got.needs_mov_fallback (core.num.I64.wrapping_sub (core.num.I64.wrapping_add v a) p) rtype imm = ok true)
    (choice : bald_x86_got_relax.GotWrite.decide kind rtype pic imm (v, a, p) = ok .Slot)
    (start : 2 ≤ off.val) (opcode : Has s.val (off.val - 2) 0x8b) :
    got.relax s off (rtype, kind) (pic, imm) (n, after) (v, a, p) = ok (false, s) := by
  obtain ⟨b, sub2, sub2_w, b_is⟩ := Straight.minusSize off 2#usize (by simp; omega)
  simp only [UScalar.ofNatCore_val_eq] at b_is
  have inside := opcode.lt
  obtain ⟨old, back, cut, _, put⟩ := index_mut s b (by omega)
  obtain ⟨t, run, is⟩ := update (back 141#u8) b 139#u8 (by rw [put, edited_length]; omega)
  have same : t = s := by
    apply Slice.eq_iff _ _ |>.mpr
    rw [is, put, b_is]
    apply List.ext_getElem?; intro k
    simp only [edited, edited_length, List.length_cons, List.length_nil]
    split_ifs <;> first | omega | rfl | (rw [show k = off.val - 2 by omega, Nat.sub_self]; exact opcode.symm)
  rcases load with rfl | rfl <;>
    simp only [got.relax, sub2, sub2_w, cut, sap, away, got.rewrite_out_of_reach, choice, run, same, lift, bind_ok, bind_tc_ok, uncurry, ite_true]

omit pic v a p n after in
/-- Arithmetic out of reach keeps its slot. -/
theorem keep_arithmetic {kind : bald_x86_got_relax.GotUse} (alu : kind = .RelaxAluToImmediate ∨ kind = .RelaxAlu32ToImmediate)
    (pic imm : Bool) (nop : Std.U8 × Bool) (address : Std.I64 × Std.I64 × Std.I64)
    (choice : bald_x86_got_relax.GotWrite.decide kind rtype pic imm address = ok .Slot) :
    got.relax s off (rtype, kind) (pic, imm) nop address = ok (false, s) := by
  rcases alu with rfl | rfl <;> simp only [got.relax, choice, bind_ok, bind_tc_ok, uncurry]

/-- So does a branch, and what has no other form. -/
theorem keep_branch {x : Int} (is : Is (core.num.I64.wrapping_sub (core.num.I64.wrapping_add v a) p) x)
    (imm : Bool) (kind : bald_x86_got_relax.GotUse)
    (far : kind = .Slot ∨ kind = .RelaxCallToDirect ∧ ¬ Small 32 (SystemLink.reduce .signed (if after then x + 1 else x)) ∨
      kind = .RelaxJumpToDirect ∧ ¬ Small 32 (SystemLink.reduce .signed (x + 1))) :
    got.relax s off (rtype, kind) (pic, imm) (n, after) (v, a, p) = ok (false, s) := by
  have is' : Is (core.num.I64.wrapping_add (core.num.I64.wrapping_sub (core.num.I64.wrapping_add v a) p) 1#i64) (x + 1) := is.add (Is.self 1#i64)
  rcases far with rfl | ⟨rfl, far⟩ | ⟨rfl, far⟩
  · simp only [got.relax, uncurry]
  · cases after <;> simp only [Bool.false_eq_true, ite_true, ite_false] at far
    · rw [← is.val] at far
      simp only [got.relax, sap, check_i32, far, core.result.Result.is_err, lift, bind_ok, bind_tc_ok, uncurry, Bool.false_eq_true, ite_true, ite_false]
    · rw [← is'.val] at far
      simp only [got.relax, sap, check_i32, far, core.result.Result.is_err, lift, bind_ok, bind_tc_ok, uncurry, Bool.false_eq_true, ite_true, ite_false]
  · rw [← is'.val] at far
    simp only [got.relax, sap, check_i32, far, core.result.Result.is_err, lift, bind_ok, bind_tc_ok, uncurry, Bool.false_eq_true, ite_true, ite_false]

/-- The section after the reference's change, whose field gets this value. -/
def changed (l : List Std.U8) (c : SystemLink.Lower.Change) (r : Nat) (field : Nat) (v : Int) : List Std.U8 :=
  (l.setSlice! (field - (r - c.start)) (codes c.code)).setSlice! field (little 4 (CoreLink.Patch.word 4 v))

/-- What the reference's rule for a direct operand asks for and gives. -/
theorem direct_shape {c : SystemLink.Contribution} {r : SystemLink.Reloc} {change : SystemLink.Lower.Change}
    (h : SystemLink.Lower.direct c r = some change) :
    2 ≤ r.offset ∧ change.start = r.offset - 2 ∧ (r.code = 42 ∧ change.code = [0x8d] ∨ r.code = 41 ∧ change.code = [0x67, 0xe8] ∨
      r.code = 41 ∧ change.code = [0x67, 0xe9]) := by
  have far (n : Nat) {x : List Nat} (e : SystemLink.Lower.before c r.offset n = x) (some_ : x ≠ []) : n ≤ r.offset := by
    unfold SystemLink.Lower.before at e; split at e
    · assumption
    · exact absurd e.symm some_
  unfold SystemLink.Lower.direct at h
  split at h
  · rename_i rex m code before
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, held] at h
    obtain ⟨_, _, h⟩ := h
    cases Option.some.inj h
    exact ⟨by have := far 3 before (by simp); omega, rfl, .inl ⟨code, rfl⟩⟩
  · rename_i code before
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, held] at h
    obtain ⟨_, _, h⟩ := h
    cases Option.some.inj h
    exact ⟨far 2 before (by simp), rfl, .inr (.inl ⟨code, rfl⟩)⟩
  · rename_i code before
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, held] at h
    obtain ⟨_, _, h⟩ := h
    cases Option.some.inj h
    exact ⟨far 2 before (by simp), rfl, .inr (.inr ⟨code, rfl⟩)⟩
  · simp at h

/-- With GNU ld's padding, a load and a call become the reference's code. The
reference pads a jump in front and Bald pads it behind, as GNU ld and LLD do. -/
theorem direct_written {c : SystemLink.Contribution} {r : SystemLink.Reloc} {change : SystemLink.Lower.Change}
    (h : SystemLink.Lower.direct c r = some change) {x : Int}
    (is : Is (core.num.I64.wrapping_sub (core.num.I64.wrapping_add v a) p) x) (fits : Small 32 (SystemLink.reduce .signed x))
    (start : 2 ≤ off.val) (room : off.val + 4 ≤ s.val.length) :
    (change.code = [0x8d] ∧ ∃ t, got.relax s off (rtype, .RelaxMovToLea) (pic, false) (n, after) (v, a, p) = ok (true, t) ∧
        t.val = changed s.val change r.offset off.val x) ∨
    (change.code = [0x67, 0xe8] ∧ ∃ t, got.relax s off (rtype, .RelaxCallToDirect) (pic, false) (103#u8, false) (v, a, p) = ok (true, t) ∧
        t.val = changed s.val change r.offset off.val x) ∨
    (change.code = [0x67, 0xe9] ∧ (Small 32 (SystemLink.reduce .signed (x + 1)) →
      ∃ t, got.relax s off (rtype, .RelaxJumpToDirect) (pic, false) (n, after) (v, a, p) = ok (true, t) ∧
        t.val = s.val.setSlice! (off.val - 2) ([byte 0xe9] ++ little 4 (CoreLink.Patch.word 4 (x + 1)) ++ [byte 0x90]))) := by
  obtain ⟨two, at_, shape⟩ := direct_shape h
  have back : off.val - (r.offset - change.start) = off.val - 2 := by omega
  rcases shape with ⟨_, code⟩ | ⟨_, code⟩ | ⟨_, code⟩
  · obtain ⟨t, run, is'⟩ := relax_load s off rtype pic n after v a p (.inl rfl) is fits start room
    exact .inl ⟨code, t, run, by rw [is', changed, back, code]⟩
  · obtain ⟨t, run, is'⟩ := relax_call s off rtype pic 103#u8 false v a p is (by simpa using fits) start room
    refine .inr (.inl ⟨code, t, run, ?_⟩)
    rw [is', changed, back, code, join _ _ _ _ _ (by simp [codes]; omega)]; rfl
  · exact .inr (.inr ⟨code, fun fits' => relax_jump s off rtype pic n after v a p is fits' start room⟩)

#print axioms relax_load
#print axioms relax_call
#print axioms relax_jump
#print axioms relax_immediate
#print axioms relax_load_immediate
#print axioms keep_load
#print axioms keep_arithmetic
#print axioms keep_branch
#print axioms direct_written

end Apply
