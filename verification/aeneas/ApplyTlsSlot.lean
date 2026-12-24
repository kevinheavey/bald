import ApplyTlsModule

/-! Accesses that keep a slot of the GOT, or that change to one with the offset
from the thread pointer. The loader or the linker fills the slot. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
open LinkReference.TlsLower
set_option linter.unusedSimpArgs false

namespace Apply
variable {σ : Type} [Foreign σ] [ForeignCalls σ]

/-- A slot of the GOT, whose address is `g` modulo 2^64. -/
def Holds (i : ApplyInput (σ := σ)) (slot : tls.TlsSlot) (g : Int) : Prop := ∃ w, tls.tls_entry i slot = ok (.Ok w) ∧ Is w g

/-- The slot takes the place of the access: the output is shared and GNU ld's
form of it has such a slot, or another file can define the variable. -/
def Slotwise (i : ApplyInput (σ := σ)) : Prop :=
  i.layout.shared = false ∧ tls.shared_initial_exec i = ok false ∧ tls.imported i = ok true ∨
  tls.shared_initial_exec i = ok true ∧ ∃ b, tls.imported i = ok b

theorem relative {w a p : Std.I64} {g : Int} (h : Is w g) :
    Is (core.num.I64.wrapping_sub (core.num.I64.wrapping_add w a) p) (g + a.val - p.val) := (h.add (Is.self a)).sub (Is.self p)

section
variable (I : Bool) (s : Slice Std.U8) (i : ApplyInput (σ := σ)) {g : Int}

/-- A GOTTPOFF field keeps its slot in a shared output and for an imported variable. -/
theorem keeps_offset (entry : Holds i .TpOff g) (kept : i.layout.shared = true ∨ i.layout.shared = false ∧ tls.imported i = ok true)
    (back : i.addend = (-4)#i64) (fits : Small 32 (SystemLink.reduce .signed (g + i.addend.val - i.place.val))) (room : i.off.val + 4 ≤ s.val.length) :
    Wrote (tls.apply I s i .GotTpOffset) s i.off.val false (little 4 (CoreLink.Patch.word 4 (g + i.addend.val - i.place.val))) := by
  obtain ⟨w, found, w_is⟩ := entry
  obtain ⟨t, put, t_is⟩ := put_i32 I s i (relative (a := i.addend) (p := i.place) w_is) fits room
  have same : ((-4)#i64 != (-4)#i64) = false := by decide
  rw [back] at put
  refine ⟨t, ?_, t_is⟩
  rcases kept with shared | ⟨static, bound⟩
  · simp only [tls.apply, tls.apply_got_tp_offset, shared, back, same, found, put, core.result.Result.Insts.CoreOpsTry.branch, lift, bind_ok, bind_tc_ok,
      uncurry, Bool.false_eq_true, ite_true, ite_false]
  · simp only [tls.apply, tls.apply_got_tp_offset, static, bound, back, same, found, put, core.result.Result.Insts.CoreOpsTry.branch, lift, bind_ok,
      bind_tc_ok, uncurry, Bool.false_eq_true, ite_true, ite_false]

/-- The other accesses of a shared output keep their two-word slots. -/
theorem keeps_index (entry : Holds i .Index g) (shared : i.layout.shared = true) (exec : tls.shared_initial_exec i = ok false)
    (fits : Small 32 (SystemLink.reduce .signed (g + i.addend.val - i.place.val))) (room : i.off.val + 4 ≤ s.val.length) :
    Wrote (tls.apply I s i .GeneralDynamic) s i.off.val false (little 4 (CoreLink.Patch.word 4 (g + i.addend.val - i.place.val))) := by
  obtain ⟨w, found, w_is⟩ := entry
  obtain ⟨t, put, t_is⟩ := put_i32 I s i (relative (a := i.addend) (p := i.place) w_is) fits room
  refine ⟨t, ?_, t_is⟩
  simp only [tls.apply, tls.apply_general_dynamic, shared, exec, found, put, core.result.Result.Insts.CoreOpsTry.branch, lift, bind_ok, bind_tc_ok,
    uncurry, Bool.false_eq_true, ite_true, ite_false]

theorem keeps_descriptor (entry : Holds i .Descriptor g) (shared : i.layout.shared = true) (exec : tls.shared_initial_exec i = ok false)
    (fits : Small 32 (SystemLink.reduce .signed (g + i.addend.val - i.place.val))) (room : i.off.val + 4 ≤ s.val.length) :
    Wrote (tls.apply I s i .Descriptor) s i.off.val false (little 4 (CoreLink.Patch.word 4 (g + i.addend.val - i.place.val))) := by
  obtain ⟨w, found, w_is⟩ := entry
  obtain ⟨t, put, t_is⟩ := put_i32 I s i (relative (a := i.addend) (p := i.place) w_is) fits room
  refine ⟨t, ?_, t_is⟩
  simp only [tls.apply, tls.apply_descriptor, shared, exec, found, put, core.result.Result.Insts.CoreOpsTry.branch, lift, bind_ok, bind_tc_ok,
    uncurry, Bool.false_eq_true, ite_true, ite_false]

/-- TLSGD and its call load the offset from its slot. The new field is 8 or 9
bytes further, and counts from its own end. -/
theorem general_dynamic_slot (through : Slotwise i) (entry : Holds i .RelaxedTpOff g) (wide : i.obj.elf32 = false) {f : Form} {c : Callee}
    (form : (gdForm (ahead i.src.val i.rela.r_offset.val 4) (next i.src.val (i.rela.r_offset.val + 4) 15)).or
      (gdForm (ahead i.src.val i.rela.r_offset.val 3) (next i.src.val (i.rela.r_offset.val + 4) 15)) = some (f, c))
    (inside : i.rela.r_offset.val + 12 ≤ i.src.val.length) (room : i.off.val + f.code.length ≤ s.val.length + f.back)
    (start : f.back ≤ i.off.val)
    (fits : Small 32 (SystemLink.reduce .signed (g - i.place.val - (16 - f.back : Int)))) :
    ∃ t, tls.apply I s i .GeneralDynamic = ok (.Ok true, t) ∧
      t.val = replaced s.val {f with code := loadTP ++ [0x48, 0x03, 0x05, 0, 0, 0, 0] ++ f.code.drop 16} i.off.val (g - i.place.val - (16 - f.back : Int)) := by
  obtain ⟨w, found, w_is⟩ := entry
  rcases gd_form i.src i.rela.r_offset form inside with ⟨run, rfl, _⟩ | ⟨run, rfl, _⟩
  · change i.off.val + 16 ≤ s.val.length + 4 at room
    have v : Is (core.num.I64.wrapping_sub (core.num.I64.wrapping_sub w i.place) 12#i64) (g - i.place.val - 12) :=
      (w_is.sub (Is.self i.place)).sub (Is.self 12#i64)
    change Small 32 (SystemLink.reduce .signed (g - i.place.val - 12)) at fits
    rw [← v.val] at fits
    obtain ⟨t, e, u, write, add, add_w, put, u_is⟩ := gd_small s i.off true start (by omega) _ v.word32
    refine ⟨u, ?_, u_is⟩
    have eight : IScalar.hcast .Usize 8#i64 = 8#usize := by
      refine (UScalar.eq_equiv _ _).mpr (Eq.trans ?_ (UScalar.ofNatCore_val_eq _).symm)
      exact widened 8#64 (by decide) (by decide)
    have sum : 8#i64 + 4#i64 = ok 12#i64 := rfl
    have sum_w : Std.I64.wrapping_add 8#i64 4#i64 = 12#i64 := rfl
    rcases through with ⟨static, exec, bound⟩ | ⟨exec, b, bound⟩
    · simp only [tls.apply, tls.apply_general_dynamic, static, bound, wide, exec, run, write, sum, sum_w, tls.relaxed_offset, found, check_i32, fits,
        core.result.Result.is_err, core.result.Result.Insts.CoreOpsTry.branch, eight, add, add_w, put, lift, bind_ok, bind_tc_ok, uncurry,
        Bool.false_eq_true, ite_true, ite_false]
    · cases sh : i.layout.shared <;> cases b <;>
        simp only [tls.apply, tls.apply_general_dynamic, sh, bound, wide, exec, run, write, sum, sum_w, tls.relaxed_offset, found, check_i32, fits,
          core.result.Result.is_err, core.result.Result.Insts.CoreOpsTry.branch, eight, add, add_w, put, lift, bind_ok, bind_tc_ok, uncurry,
          Bool.false_eq_true, ite_true, ite_false]
  · change i.off.val + 22 ≤ s.val.length + 3 at room
    have v : Is (core.num.I64.wrapping_sub (core.num.I64.wrapping_sub w i.place) 13#i64) (g - i.place.val - 13) :=
      (w_is.sub (Is.self i.place)).sub (Is.self 13#i64)
    change Small 32 (SystemLink.reduce .signed (g - i.place.val - 13)) at fits
    rw [← v.val] at fits
    obtain ⟨t, e, u, write, add, add_w, put, u_is⟩ := gd_large s i.off true start (by omega) _ v.word32
    refine ⟨u, ?_, u_is⟩
    have nine : IScalar.hcast .Usize 9#i64 = 9#usize := by
      refine (UScalar.eq_equiv _ _).mpr (Eq.trans ?_ (UScalar.ofNatCore_val_eq _).symm)
      exact widened 9#64 (by decide) (by decide)
    have sum : 9#i64 + 4#i64 = ok 13#i64 := rfl
    have sum_w : Std.I64.wrapping_add 9#i64 4#i64 = 13#i64 := rfl
    rcases through with ⟨static, exec, bound⟩ | ⟨exec, b, bound⟩
    · simp only [tls.apply, tls.apply_general_dynamic, static, bound, wide, exec, run, write, sum, sum_w, tls.relaxed_offset, found, check_i32, fits,
        core.result.Result.is_err, core.result.Result.Insts.CoreOpsTry.branch, nine, add, add_w, put, lift, bind_ok, bind_tc_ok, uncurry,
        Bool.false_eq_true, ite_true, ite_false]
    · cases sh : i.layout.shared <;> cases b <;>
        simp only [tls.apply, tls.apply_general_dynamic, sh, bound, wide, exec, run, write, sum, sum_w, tls.relaxed_offset, found, check_i32, fits,
          core.result.Result.is_err, core.result.Result.Insts.CoreOpsTry.branch, nine, add, add_w, put, lift, bind_ok, bind_tc_ok, uncurry,
          Bool.false_eq_true, ite_true, ite_false]

/-- LEA becomes a load of the slot. -/
theorem descriptor_slot (through : Slotwise i) (entry : Holds i .RelaxedTpOff g)
    (scan : bald_reloc_scan.tlsdesc_relaxable i.src i.rela.r_offset (i.rtype = bald_elf_types.R_X86_64_CODE_4_GOTPC32_TLSDESC) i.obj.elf32 = ok true)
    (start : 2 ≤ i.off.val) (room : i.off.val + 4 ≤ s.val.length) (fits : Small 32 (SystemLink.reduce .signed (g - 4 - i.place.val))) :
    ∃ t, tls.apply I s i .Descriptor = ok (.Ok false, t) ∧
      t.val = (s.val.setSlice! (i.off.val - 2) (codes [0x8b])).setSlice! i.off.val (little 4 (CoreLink.Patch.word 4 (g - 4 - i.place.val))) := by
  obtain ⟨w, found, w_is⟩ := entry
  have v : Is (core.num.I64.wrapping_sub (core.num.I64.wrapping_sub w 4#i64) i.place) (g - 4 - i.place.val) :=
    (w_is.sub (Is.self 4#i64)).sub (Is.self i.place)
  obtain ⟨b, sub2, sub2_w, b_is⟩ := Straight.minusSize i.off 2#usize (by simp; omega)
  simp only [UScalar.ofNatCore_val_eq] at b_is
  obtain ⟨old, back, cut, _, set⟩ := index_mut s b (by omega)
  obtain ⟨t, put, t_is⟩ := put_i32 I (back 139#u8) i v fits (by rw [set, edited_length]; omega)
  refine ⟨t, ?_, by rw [t_is, set, b_is]; rfl⟩
  rcases through with ⟨static, exec, bound⟩ | ⟨exec, b, bound⟩
  · simp only [tls.apply, tls.apply_descriptor, static, bound, exec, scan, sub2, sub2_w, cut, found, put, core.result.Result.Insts.CoreOpsTry.branch, lift,
      bind_ok, bind_tc_ok, uncurry, Bool.false_eq_true, ite_true, ite_false]
  · cases sh : i.layout.shared <;> cases b <;>
      simp only [tls.apply, tls.apply_descriptor, sh, bound, exec, scan, sub2, sub2_w, cut, found, put, core.result.Result.Insts.CoreOpsTry.branch, lift,
        bind_ok, bind_tc_ok, uncurry, Bool.false_eq_true, ite_true, ite_false]

end
#print axioms keeps_offset
#print axioms keeps_index
#print axioms keeps_descriptor
#print axioms general_dynamic_slot
#print axioms descriptor_slot

end Apply
