import ApplyTlsForms

/-! The applier's code for accesses with one instruction. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
open LinkReference.TlsLower
set_option linter.unusedSimpArgs false

namespace Apply
variable {σ : Type} [Foreign σ] [ForeignCalls σ]

theorem finish4 (l : List Std.U8) (off : Nat) (w x y z : Nat) (v : Int) (start : 4 ≤ off) (first_ : Has l (off - 4) w) :
    (l.setSlice! (off - 3) [byte x, byte y, byte z]).setSlice! off (little 4 (CoreLink.Patch.word 4 v)) =
      replaced l ⟨4, [w, x, y, z, 0, 0, 0, 0], some 4⟩ off v := by
  rw [keep l _ (off - 4) (off - 3) (byte w) (by omega) first_, join _ _ _ _ _ (by simp; omega)]
  exact (overlay l (codes [w, x, y, z]) (codes [0, 0, 0, 0]) [] (little 4 (CoreLink.Patch.word 4 v)) (off - 4) (off - 4 + 4) (by simp [codes])
    (by simp [codes, little_length])).symm

theorem finish6 (l : List Std.U8) (off : Nat) (tail : List Nat) (six : tail.length = 6) (v : Int) (start : 6 ≤ off) :
    (l.setSlice! (off - 6) (codes tail)).setSlice! off (little 4 (CoreLink.Patch.word 4 v)) =
      replaced l ⟨6, tail ++ [0, 0, 0, 0], some 6⟩ off v := by
  have long : (codes tail).length = 6 := by simp [codes, six]
  rw [join _ _ _ _ _ (by omega)]
  have split : codes (tail ++ [0, 0, 0, 0]) = codes tail ++ (codes [0, 0, 0, 0] ++ []) := by simp [codes]
  simp only [replaced, split]
  rw [overlay _ _ _ _ _ _ _ (by omega) (by simp [codes, little_length]), List.append_nil]

/-- The reference's choice of a form for an access with one instruction. -/
def formOf (rtype : Nat) (l : List Std.U8) (p : Nat) : Option Form :=
  match rtype with
  | 22 => ieForm (ahead l p 3)
  | 34 => descForm (ahead l p 3)
  | 44 => apxForm 0x8b (ahead l p 4)
  | 45 => apxForm 0x8d (ahead l p 4)
  | 50 => evexForm (ahead l p 6)
  | _ => none

theorem ahead_small (l : List Std.U8) (p n : Nat) : ∀ x ∈ ahead l p n, x < 256 := by
  intro b mem; unfold ahead at mem; split at mem
  · obtain ⟨u, _, rfl⟩ := List.mem_map.mp mem; exact u.bv.isLt
  · simp at mem

/-- The `n` bytes of the section before the field are still those of the object. -/
def Fresh (s : Slice Std.U8) (i : ApplyInput (σ := σ)) (n : Nat) : Prop :=
  ∀ k ≤ n, k ≤ i.rela.r_offset.val → s.val[i.off.val - k]? = i.src.val[i.rela.r_offset.val - k]?

theorem index {o : Std.U64} {n : Nat} (h : o.val + 4 ≤ n) (top : n ≤ Std.Usize.max) :
    ∃ off : Std.Usize, UScalar.cast .Usize o = off ∧ off.val = o.val := ⟨_, rfl, offset (by omega)⟩

omit [ForeignCalls σ] in
/-- The rewrite of a GOTTPOFF access, before its field is written. -/
theorem rewritten (s : Slice Std.U8) (i : ApplyInput (σ := σ)) {f : Form} (back : i.addend = (-4)#i64)
    (code : i.rtype.val = 22 ∨ i.rtype.val = 44 ∨ i.rtype.val = 50)
    (form : formOf i.rtype.val i.src.val i.rela.r_offset.val = some f) (fresh : Fresh s i f.back)
    (after : i.rela.r_offset.val + 4 ≤ i.src.val.length) (room : i.off.val + 4 ≤ s.val.length) (start : f.back ≤ i.off.val) :
    ∃ t, tls.rewrite_got_tp_offset s i = ok (true, t) ∧ t.val.length = s.val.length ∧
      ∀ v, t.val.setSlice! i.off.val (little 4 (CoreLink.Patch.word 4 v)) = replaced s.val f i.off.val v := by
  have top : i.src.val.length ≤ Std.Usize.max := i.src.property
  obtain ⟨o, o_eq, o_is⟩ := index after top
  have small := ahead_small i.src.val i.rela.r_offset.val
  have six (n : Nat) (e : i.rtype.val = n) (lt : n < 2 ^ 32) : i.rtype = ⟨BitVec.ofNat 32 n⟩ := Apply.code e lt
  rcases code with is | is | is <;> rw [is] at form
  · have word := six 22 is (by decide)
    obtain ⟨p, op, r, bytes, rex, lt, shape⟩ := ie_shape form (small 3)
    obtain ⟨le, has, _⟩ := before_field bytes rfl (by decide)
    have h0 := has 0 (by decide); have h1 := has 1 (by decide); have h2 := has 2 (by decide)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2
    rw [← o_is] at h0 h1 h2 le after
    rw [show o.val - 3 + 1 = o.val - 2 by omega] at h1
    rw [show o.val - 3 + 2 = o.val - 1 by omega] at h2
    have three : 3 ≤ i.off.val := by rcases shape with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact start
    have not6 : (⟨BitVec.ofNat 32 22⟩ : Std.U32) ≠ bald_elf_types.R_X86_64_CODE_6_GOTTPOFF := by unfold bald_elf_types.R_X86_64_CODE_6_GOTTPOFF; decide
    have not4 : (⟨BitVec.ofNat 32 22⟩ : Std.U32) ≠ bald_elf_types.R_X86_64_CODE_4_GOTTPOFF := by unfold bald_elf_types.R_X86_64_CODE_4_GOTTPOFF; decide
    have finish_ (kind : bald_reloc_scan.GotTpRewrite) (q e m : Nat)
        (scan : bald_reloc_scan.gottpoff_relaxable ⟨BitVec.ofNat 32 22⟩ i.src i.rela.r_offset = ok (some kind))
        (run : ∃ t, bald_reloc_scan.rewrite_gottpoff s i.off i.src o kind false = ok t ∧ t.val = s.val.setSlice! (i.off.val - 3) [byte q, byte e, byte m]) :
        ∃ t, tls.rewrite_got_tp_offset s i = ok (true, t) ∧ t.val.length = s.val.length ∧
          ∀ v, t.val.setSlice! i.off.val (little 4 (CoreLink.Patch.word 4 v)) = replaced s.val ⟨3, [q, e, m, 0, 0, 0, 0], some 3⟩ i.off.val v := by
      obtain ⟨t, run, t_is⟩ := run
      refine ⟨t, ?_, by rw [t_is, edited_length], fun v => by rw [t_is]; exact finish _ _ _ _ _ _ three⟩
      simp only [tls.rewrite_got_tp_offset, word, not6, not4, scan, o_eq, run, lift, bind_ok, bind_tc_ok, decide_false, Bool.false_eq_true, ite_true, ite_false]
    rcases shape with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, ne, rfl⟩
    · exact finish_ .MovImm _ _ _
        (relaxable i.src _ o _ o_eq p r 0x8b lt le after h0 h1 h2 .MovImm (.inr ⟨rfl, rex, .inl ⟨rfl, rfl⟩⟩))
        (rewrite_run s i.src i.off o .MovImm false p r _ _ _ lt le h0 h2 three (by omega) (.inr ⟨rfl, rex, .inl ⟨rfl, rfl, rfl, rfl⟩⟩))
    · exact finish_ .AddImm _ _ _
        (relaxable i.src _ o _ o_eq p 4 3 lt le after h0 h1 h2 .AddImm (.inr ⟨rfl, rex, .inr (.inl ⟨rfl, rfl, rfl⟩)⟩))
        (rewrite_run s i.src i.off o .AddImm false p 4 _ _ _ lt le h0 h2 three (by omega) (.inr ⟨rfl, rex, .inr (.inl ⟨rfl, rfl, rfl, rfl⟩)⟩))
    · exact finish_ .LeaDisp _ _ _
        (relaxable i.src _ o _ o_eq p r 3 lt le after h0 h1 h2 .LeaDisp (.inr ⟨rfl, rex, .inr (.inr ⟨rfl, ne, rfl⟩)⟩))
        (rewrite_run s i.src i.off o .LeaDisp false p r _ _ _ lt le h0 h2 three (by omega) (.inr ⟨rfl, rex, .inr (.inr ⟨rfl, rfl, rfl, rfl⟩)⟩))
  · have word := six 44 is (by decide)
    obtain ⟨p, r, bytes, map, low, lt, rfl⟩ := apx_shape form (small 4)
    obtain ⟨le, has, _⟩ := before_field bytes rfl (by decide)
    have h0 := has 0 (by decide); have h1 := has 1 (by decide); have h2 := has 2 (by decide); have h3 := has 3 (by decide)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3
    have there : Has s.val (i.off.val - 4) 0xd5 := (fresh 4 (Nat.le_refl 4) le).trans h0
    rw [← o_is] at h0 h1 h2 h3 le after
    rw [show o.val - 4 + 1 = o.val - 3 by omega] at h1
    rw [show o.val - 4 + 2 = o.val - 2 by omega] at h2
    rw [show o.val - 4 + 3 = o.val - 1 by omega] at h3
    change 4 ≤ i.off.val at start
    obtain ⟨t, run, t_is⟩ := rewrite_run s i.src i.off o .MovImm true p r _ _ _ lt (by omega) h1 h3 (by omega) (by omega)
      (.inl ⟨rfl, rfl, low, map, rfl, rfl, rfl⟩)
    have scan := relaxable i.src _ o _ o_eq p r 0x8b lt (by omega) after h1 h2 h3 .MovImm (.inl ⟨rfl, rfl, rfl, low, map, le, h0⟩)
    refine ⟨t, ?_, by rw [t_is, edited_length], fun v => by rw [t_is]; exact finish4 _ _ _ _ _ _ _ start there⟩
    have not6 : (⟨BitVec.ofNat 32 44⟩ : Std.U32) ≠ bald_elf_types.R_X86_64_CODE_6_GOTTPOFF := by unfold bald_elf_types.R_X86_64_CODE_6_GOTTPOFF; decide
    have is4 : (⟨BitVec.ofNat 32 44⟩ : Std.U32) = bald_elf_types.R_X86_64_CODE_4_GOTTPOFF := by unfold bald_elf_types.R_X86_64_CODE_4_GOTTPOFF; rfl
    have run' : bald_reloc_scan.rewrite_gottpoff s i.off i.src o .MovImm (decide ((⟨BitVec.ofNat 32 44⟩ : Std.U32) = bald_elf_types.R_X86_64_CODE_4_GOTTPOFF)) = ok t := by
      rw [decide_eq_true is4]; exact run
    simp only [tls.rewrite_got_tp_offset, word, not6, scan, o_eq, run', lift, bind_ok, bind_tc_ok, ite_true, ite_false]
  · have word := six 50 is (by decide)
    obtain ⟨le, x, tail, run, six_, x_is, rfl⟩ := evex_run i.src i.rela.r_offset form after
    change 6 ≤ i.off.val at start
    obtain ⟨a, sub6, sub6_w, a_is⟩ := Straight.minusSize i.off 6#usize (by simp; omega)
    simp only [UScalar.ofNatCore_val_eq] at a_is
    obtain ⟨old, back_, cut, copy, put⟩ := paste s x a i.off (by simp; omega) (by omega)
    have is6 : (⟨BitVec.ofNat 32 50⟩ : Std.U32) = bald_elf_types.R_X86_64_CODE_6_GOTTPOFF := by unfold bald_elf_types.R_X86_64_CODE_6_GOTTPOFF; rfl
    refine ⟨_, ?_, by rw [put, edited_length], fun v => by rw [put, a_is, x_is]; exact finish6 _ _ _ six_ _ start⟩
    simp only [tls.rewrite_got_tp_offset, word, is6, back, run, sub6, sub6_w, cut, copy, lift, bind_ok, bind_tc_ok, uncurry, ite_true]

/-- An access through a TLS slot of the GOT becomes local-exec code. -/
theorem initial_exec (I : Bool) (s : Slice Std.U8) (i : ApplyInput (σ := σ)) {x : Int} (h : Local s i x) {f : Form} (back : i.addend = (-4)#i64)
    (code : i.rtype.val = 22 ∨ i.rtype.val = 44 ∨ i.rtype.val = 50)
    (form : formOf i.rtype.val i.src.val i.rela.r_offset.val = some f) (fresh : Fresh s i f.back)
    (after : i.rela.r_offset.val + 4 ≤ i.src.val.length) (room : i.off.val + 4 ≤ s.val.length) (start : f.back ≤ i.off.val) :
    ∃ t, tls.apply I s i .GotTpOffset = ok (.Ok false, t) ∧ t.val = replaced s.val f i.off.val x := by
  obtain ⟨u, run, long, is⟩ := rewritten s i back code form fresh after room start
  obtain ⟨v, value, v_is⟩ := h.value
  obtain ⟨t, put, t_is⟩ := put_i32 I u i v_is h.fits (by omega)
  refine ⟨t, ?_, by rw [t_is, is]⟩
  simp only [tls.apply, tls.apply_got_tp_offset, h.static, h.bound, run, value, put, core.result.Result.Insts.CoreOpsTry.branch, lift, bind_ok, bind_tc_ok,
    uncurry, Bool.false_eq_true, ite_true, ite_false]

private theorem names (rex r : Nat) (h : rex = 0x48 ∨ rex = 0x4c) (lt : r < 8) :
    ∃ g : Std.U8, (⟨(byte rex &&& 4#u8).bv <<< 1⟩ : Std.U8) ||| byte r = g ∧
      (byte rex &&& 72#u8) ||| ((⟨g.bv >>> 3⟩ : Std.U8) &&& 1#u8) = byte (0x48 + (rex >>> 2 &&& 1)) ∧
      192#u8 ||| (g &&& 7#u8) = byte (0xc0 + r) := by
  refine ⟨_, rfl, ?_⟩
  rcases h with rfl | rfl <;> interval_cases r <;> decide +kernel

/-- The scan finds the instruction that the applier then changes, also where its address becomes a load from the GOT. -/
theorem descriptor_scan {src : Slice Std.U8} {at_ : Std.U64} {n : Nat} {f : Form} (code : n = 34 ∨ n = 45) (form : formOf n src.val at_.val = some f) (after : at_.val + 4 ≤ src.val.length) :
    bald_reloc_scan.tlsdesc_relaxable src at_ (decide (n = 45)) false = ok true := by
  have top : src.val.length ≤ Std.Usize.max := src.property
  obtain ⟨o, o_eq, o_is⟩ := index after top
  have small := ahead_small src.val at_.val
  have m2 : byte 0x8d = 141#u8 := rfl
  rcases code with rfl | rfl
  · obtain ⟨p, r, bytes_, rex, lt, rfl⟩ := desc_shape form (small 3)
    obtain ⟨le, has, _⟩ := before_field bytes_ rfl (by decide)
    have h0 := has 0 (by decide); have h1 := has 1 (by decide); have h2 := has 2 (by decide)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2
    rw [← o_is] at h0 h1 h2 le after
    rw [show o.val - 3 + 1 = o.val - 2 by omega] at h1
    rw [show o.val - 3 + 2 = o.val - 1 by omega] at h2
    obtain ⟨e, add4, add4_w, e_is⟩ := Straight.plusSize o 4#usize (by simp; omega)
    obtain ⟨a, sub3, sub3_w, a_is⟩ := Straight.minusSize o 3#usize (by simp; omega)
    obtain ⟨b, sub2, sub2_w, b_is⟩ := Straight.minusSize o 2#usize (by simp; omega)
    obtain ⟨c, sub1, sub1_w, c_is⟩ := Straight.minusSize o 1#usize (by simp; omega)
    simp only [UScalar.ofNatCore_val_eq] at a_is b_is c_is e_is
    have low : ¬ o < 3#usize := by simp [UScalar.lt_equiv]; omega
    have high : ¬ e > Slice.len src := by simp [UScalar.lt_equiv]; omega
    obtain ⟨_, _, _, rip_, _⟩ := register_bytes r lt
    have w0 := h0.read a a_is; have w1 := h1.read b b_is; have w2 := h2.read c c_is
    obtain ⟨none_, none_w⟩ : (3#usize : Std.Usize) + core.convert.num.FromUsizeBool.from false = ok 3#usize ∧
        Std.Usize.wrapping_add 3#usize (core.convert.num.FromUsizeBool.from false) = 3#usize := by
      obtain ⟨z, run, run_w, z_is⟩ := Straight.plusSize 3#usize (core.convert.num.FromUsizeBool.from false) (by simp [core.convert.num.FromUsizeBool.from]; scalar_tac)
      have same : z = 3#usize := (UScalar.eq_equiv _ _).mpr (by simpa [core.convert.num.FromUsizeBool.from] using z_is)
      exact ⟨by rw [run, same], by rw [run_w, same]⟩
    change bald_reloc_scan.tlsdesc_relaxable src at_ false false = ok true
    rcases rex with rfl | rfl
    · have w : byte 0x48 = ⟨72#8⟩ := rfl
      simp only [bald_reloc_scan.tlsdesc_relaxable, o_eq, none_, none_w, low, add4, add4_w, high, sub3, sub3_w, w0, sub2, sub2_w, w1, sub1, sub1_w, w2, w, m2, rip_, lift, bind_ok,
        bind_tc_ok, decide_true, Bool.false_eq_true, ite_true, ite_false]
    · have w : byte 0x4c = ⟨76#8⟩ := rfl
      simp only [bald_reloc_scan.tlsdesc_relaxable, o_eq, none_, none_w, low, add4, add4_w, high, sub3, sub3_w, w0, sub2, sub2_w, w1, sub1, sub1_w, w2, w, m2, rip_, lift, bind_ok,
        bind_tc_ok, decide_true, Bool.false_eq_true, ite_true, ite_false]
  · obtain ⟨p, r, bytes_, map, small_, lt, rfl⟩ := apx_shape form (small 4)
    obtain ⟨le, has, _⟩ := before_field bytes_ rfl (by decide)
    have h0 := has 0 (by decide); have h1 := has 1 (by decide); have h2 := has 2 (by decide); have h3 := has 3 (by decide)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3
    rw [← o_is] at h0 h1 h2 h3 le after
    rw [show o.val - 4 + 1 = o.val - 3 by omega] at h1
    rw [show o.val - 4 + 2 = o.val - 2 by omega] at h2
    rw [show o.val - 4 + 3 = o.val - 1 by omega] at h3
    obtain ⟨e, add4, add4_w, e_is⟩ := Straight.plusSize o 4#usize (by simp; omega)
    obtain ⟨d, sub4, sub4_w, d_is⟩ := Straight.minusSize o 4#usize (by simp; omega)
    obtain ⟨a, sub3, sub3_w, a_is⟩ := Straight.minusSize o 3#usize (by simp; omega)
    obtain ⟨b, sub2, sub2_w, b_is⟩ := Straight.minusSize o 2#usize (by simp; omega)
    obtain ⟨c, sub1, sub1_w, c_is⟩ := Straight.minusSize o 1#usize (by simp; omega)
    simp only [UScalar.ofNatCore_val_eq] at a_is b_is c_is d_is e_is
    have high : ¬ e > Slice.len src := by simp [UScalar.lt_equiv]; omega
    obtain ⟨_, _, _, rip_, _⟩ := register_bytes r lt
    have w0 := h1.read a a_is; have w1 := h2.read b b_is; have w2 := h3.read c c_is; have w3 := h0.read d d_is
    obtain ⟨four, one_more, one_more_w, four_is⟩ := Straight.plusSize 3#usize (core.convert.num.FromUsizeBool.from true)
      (by simp [core.convert.num.FromUsizeBool.from]; scalar_tac)
    have low : ¬ o < four := by simp [UScalar.lt_equiv, four_is, core.convert.num.FromUsizeBool.from]; omega
    have d5 : byte 0xd5 = 213#u8 := rfl
    have w_bit : ∀ p : Fin 256, p.val &&& 0xbb = 8 → byte p &&& 0xbb#u8 = 8#u8 := by decide +kernel
    replace w_bit := w_bit ⟨p, small_⟩ map
    change bald_reloc_scan.tlsdesc_relaxable src at_ true false = ok true
    simp only [bald_reloc_scan.tlsdesc_relaxable, o_eq, one_more, one_more_w, low, add4, add4_w, high, sub3, sub3_w, w0, sub2, sub2_w, w1, sub1, sub1_w, w2, sub4, sub4_w, w3, d5, w_bit, m2, rip_, lift,
      bind_ok, bind_tc_ok, decide_true, Bool.false_eq_true, ite_true, ite_false]

/-- The address of a TLS descriptor becomes the offset itself. First the instruction changes (`u`), and the offset goes there, unless it is too large. -/
theorem descriptor_put (I : Bool) (s : Slice Std.U8) (i : ApplyInput (σ := σ)) {x : Int} (static : i.layout.shared = false) (bound : tls.imported i = ok false) (wide : i.obj.elf32 = false)
    {v : Std.I64} (value : tls.local_offset i = ok v) {f : Form}
    (exec : tls.shared_initial_exec i = ok false) (code : i.rtype.val = 34 ∨ i.rtype.val = 45)
    (form : formOf i.rtype.val i.src.val i.rela.r_offset.val = some f) (fresh : Fresh s i f.back)
    (after : i.rela.r_offset.val + 4 ≤ i.src.val.length) (room : i.off.val + 4 ≤ s.val.length) (start : f.back ≤ i.off.val) :
    ∃ u : Slice Std.U8, u.val.length = s.val.length ∧ (∀ (e : Str → anyhow.Error) t, (∀ what, tls.put_i32 I u i v what = ok (.Err (e what), t)) → ∃ what, tls.apply I s i .Descriptor = ok (.Err (e what), t)) ∧
      ∀ t, (∀ what, tls.put_i32 I u i v what = ok (.Ok (), t)) → t.val = u.val.setSlice! i.off.val (little 4 (CoreLink.Patch.word 4 x)) →
        tls.apply I s i .Descriptor = ok (.Ok false, t) ∧ t.val = replaced s.val f i.off.val x := by
  have top : i.src.val.length ≤ Std.Usize.max := i.src.property
  have after_ := after
  obtain ⟨o, o_eq, o_is⟩ := index after top
  have small := ahead_small i.src.val i.rela.r_offset.val
  have six (n : Nat) (e : i.rtype.val = n) (lt : n < 2 ^ 32) : i.rtype = ⟨BitVec.ofNat 32 n⟩ := Apply.code e lt
  have shift3 (b : Std.U8) : b >>> 3#i32 = ok ⟨b.bv >>> 3⟩ := Straight.shr b 3#i32 (by decide)
  have left1 (b : Std.U8) : b <<< 1#i32 = ok ⟨b.bv <<< 1⟩ := Straight.shl b 1#i32 (by decide)
  have m2 : byte 0x8d = 141#u8 := rfl
  have c7 : byte 0xc7 = 199#u8 := rfl
  rcases code with is | is <;> rw [is] at form
  · have word := six 34 is (by decide)
    obtain ⟨p, r, bytes_, rex, lt, rfl⟩ := desc_shape form (small 3)
    obtain ⟨le, has, _⟩ := before_field bytes_ rfl (by decide)
    have h0 := has 0 (by decide); have h1 := has 1 (by decide); have h2 := has 2 (by decide)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2
    rw [← o_is] at h0 h1 h2 le after
    rw [show o.val - 3 + 1 = o.val - 2 by omega] at h1
    rw [show o.val - 3 + 2 = o.val - 1 by omega] at h2
    change 3 ≤ i.off.val at start
    obtain ⟨e, add4, add4_w, e_is⟩ := Straight.plusSize o 4#usize (by simp; omega)
    obtain ⟨a, sub3, sub3_w, a_is⟩ := Straight.minusSize o 3#usize (by simp; omega)
    obtain ⟨b, sub2, sub2_w, b_is⟩ := Straight.minusSize o 2#usize (by simp; omega)
    obtain ⟨c, sub1, sub1_w, c_is⟩ := Straight.minusSize o 1#usize (by simp; omega)
    obtain ⟨x1, sub3', sub3'_w, x_is⟩ := Straight.minusSize i.off 3#usize (by simp; omega)
    obtain ⟨y1, sub2', sub2'_w, y_is⟩ := Straight.minusSize i.off 2#usize (by simp; omega)
    obtain ⟨z1, sub1', sub1'_w, z_is⟩ := Straight.minusSize i.off 1#usize (by simp; omega)
    simp only [UScalar.ofNatCore_val_eq] at a_is b_is c_is e_is x_is y_is z_is
    obtain ⟨t1, t2, t3, one, two, three, t_is⟩ := triple' s i.off x1 y1 z1 (byte (0x48 + (p >>> 2 &&& 1))) (byte 0xc7) (byte (0xc0 + r))
      start (by omega) x_is y_is z_is
    rw [c7] at three
    refine ⟨t3, by rw [t_is, edited_length], ?_⟩
    have low : ¬ o < 3#usize := by simp [UScalar.lt_equiv]; omega
    have high : ¬ e > Slice.len i.src := by simp [UScalar.lt_equiv]; omega
    obtain ⟨reg, _, _, rip_, _⟩ := register_bytes r lt
    obtain ⟨g, g_is, first_, last⟩ := names p r rex lt
    have w0 := h0.read a a_is; have w1 := h1.read b b_is; have w2 := h2.read c c_is
    have not4 : (⟨BitVec.ofNat 32 34⟩ : Std.U32) ≠ bald_elf_types.R_X86_64_CODE_4_GOTPC32_TLSDESC := by
      unfold bald_elf_types.R_X86_64_CODE_4_GOTPC32_TLSDESC; decide
    have scan : bald_reloc_scan.tlsdesc_relaxable i.src i.rela.r_offset false false = ok true := descriptor_scan (.inl rfl) form after_
    have reads : bald_reloc_scan.tlsdesc_register i.src i.rela.r_offset = ok g := by
      simp only [bald_reloc_scan.tlsdesc_register, o_eq, sub3, sub3_w, w0, sub1, sub1_w, w2, left1, shift3, reg, g_is, lift, bind_ok, bind_tc_ok, shr1, shr2, shr3, shl1, shl3]
    constructor
    · intro e t put
      refine ⟨toStr "TP offset out of range", ?_⟩
      simp only [tls.apply, tls.apply_descriptor, static, bound, wide, exec, word, not4, scan, reads, o_eq, sub3, sub3_w, w0, shift3, first_, last,
          sub3', sub3'_w, one, sub1', sub1'_w, two, sub2', sub2'_w, three, value, put, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame, core.convert.FromSame.from, lift, bind_ok, bind_tc_ok, uncurry,
          decide_false, Bool.false_eq_true, ite_true, ite_false, shr1, shr2, shr3, shl1, shl3]
    · intro t put put_is
      refine ⟨?_, by rw [put_is, t_is]; exact finish _ _ _ _ _ _ start⟩
      simp only [tls.apply, tls.apply_descriptor, static, bound, wide, exec, word, not4, scan, reads, o_eq, sub3, sub3_w, w0, shift3, first_, last,
          sub3', sub3'_w, one, sub1', sub1'_w, two, sub2', sub2'_w, three, value, put, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame, core.convert.FromSame.from, lift, bind_ok, bind_tc_ok, uncurry,
          decide_false, Bool.false_eq_true, ite_true, ite_false, shr1, shr2, shr3, shl1, shl3]
  · have word := six 45 is (by decide)
    obtain ⟨p, r, bytes_, map, small_, lt, rfl⟩ := apx_shape form (small 4)
    obtain ⟨le, has, _⟩ := before_field bytes_ rfl (by decide)
    have h0 := has 0 (by decide); have h1 := has 1 (by decide); have h2 := has 2 (by decide); have h3 := has 3 (by decide)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3
    have there : Has s.val (i.off.val - 4) 0xd5 := (fresh 4 (Nat.le_refl 4) le).trans h0
    rw [← o_is] at h0 h1 h2 h3 le after
    rw [show o.val - 4 + 1 = o.val - 3 by omega] at h1
    rw [show o.val - 4 + 2 = o.val - 2 by omega] at h2
    rw [show o.val - 4 + 3 = o.val - 1 by omega] at h3
    change 4 ≤ i.off.val at start
    obtain ⟨e, add4, add4_w, e_is⟩ := Straight.plusSize o 4#usize (by simp; omega)
    obtain ⟨d, sub4, sub4_w, d_is⟩ := Straight.minusSize o 4#usize (by simp; omega)
    obtain ⟨a, sub3, sub3_w, a_is⟩ := Straight.minusSize o 3#usize (by simp; omega)
    obtain ⟨b, sub2, sub2_w, b_is⟩ := Straight.minusSize o 2#usize (by simp; omega)
    obtain ⟨c, sub1, sub1_w, c_is⟩ := Straight.minusSize o 1#usize (by simp; omega)
    obtain ⟨x1, sub3', sub3'_w, x_is⟩ := Straight.minusSize i.off 3#usize (by simp; omega)
    obtain ⟨y1, sub2', sub2'_w, y_is⟩ := Straight.minusSize i.off 2#usize (by simp; omega)
    obtain ⟨z1, sub1', sub1'_w, z_is⟩ := Straight.minusSize i.off 1#usize (by simp; omega)
    simp only [UScalar.ofNatCore_val_eq] at a_is b_is c_is d_is e_is x_is y_is z_is
    obtain ⟨t1, t2, t3, one, two, three, t_is⟩ := triple' s i.off x1 y1 z1 (byte (swapRex2 p)) (byte 0xc7) (byte (0xc0 + r))
      (by omega) (by omega) x_is y_is z_is
    rw [c7] at three
    refine ⟨t3, by rw [t_is, edited_length], ?_⟩
    have high : ¬ e > Slice.len i.src := by simp [UScalar.lt_equiv]; omega
    obtain ⟨reg, mov, _, rip_, _⟩ := register_bytes r lt
    have w0 := h1.read a a_is; have w1 := h2.read b b_is; have w2 := h3.read c c_is; have w3 := h0.read d d_is
    have is4 : (⟨BitVec.ofNat 32 45⟩ : Std.U32) = bald_elf_types.R_X86_64_CODE_4_GOTPC32_TLSDESC := by
      unfold bald_elf_types.R_X86_64_CODE_4_GOTPC32_TLSDESC; rfl
    have scan : bald_reloc_scan.tlsdesc_relaxable i.src i.rela.r_offset true false = ok true := descriptor_scan (.inr rfl) form after_
    constructor
    · intro e t put
      refine ⟨toStr "TP offset out of range", ?_⟩
      simp only [tls.apply, tls.apply_descriptor, static, bound, wide, exec, word, ← is4, decide_true, scan, o_eq, sub3, sub3_w, w0, swap p small_ map, sub3', sub3'_w, one,
          sub1, sub1_w, w2, shift3, reg, sub1', sub1'_w, mov, two, sub2', sub2'_w, three, value, put, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame, core.convert.FromSame.from, lift, bind_ok, bind_tc_ok,
          uncurry, Bool.false_eq_true, ite_true, ite_false, shr1, shr2, shr3, shl1, shl3]
    · intro t put put_is
      refine ⟨?_, by rw [put_is, t_is]; exact finish4 _ _ _ _ _ _ _ start there⟩
      simp only [tls.apply, tls.apply_descriptor, static, bound, wide, exec, word, ← is4, decide_true, scan, o_eq, sub3, sub3_w, w0, swap p small_ map, sub3', sub3'_w, one,
          sub1, sub1_w, w2, shift3, reg, sub1', sub1'_w, mov, two, sub2', sub2'_w, three, value, put, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame, core.convert.FromSame.from, lift, bind_ok, bind_tc_ok,
          uncurry, Bool.false_eq_true, ite_true, ite_false, shr1, shr2, shr3, shl1, shl3]

theorem descriptor (I : Bool) (s : Slice Std.U8) (i : ApplyInput (σ := σ)) {x : Int} (h : Local s i x) {f : Form}
    (exec : tls.shared_initial_exec i = ok false) (code : i.rtype.val = 34 ∨ i.rtype.val = 45)
    (form : formOf i.rtype.val i.src.val i.rela.r_offset.val = some f) (fresh : Fresh s i f.back)
    (after : i.rela.r_offset.val + 4 ≤ i.src.val.length) (room : i.off.val + 4 ≤ s.val.length) (start : f.back ≤ i.off.val) :
    ∃ t, tls.apply I s i .Descriptor = ok (.Ok false, t) ∧ t.val = replaced s.val f i.off.val x := by
  obtain ⟨v, value, v_is⟩ := h.value
  obtain ⟨u, long, _, done⟩ := descriptor_put I s i (x := x) h.static h.bound h.wide value exec code form fresh after room start
  obtain ⟨t, put, is⟩ := put_i32 I u i v_is h.fits (by omega)
  exact ⟨t, done t put is⟩

/-- The marked call through a descriptor becomes a two-byte NOP. -/
theorem descriptor_call (I : Bool) (s : Slice Std.U8) (i : ApplyInput (σ := σ)) (gone : i.layout.shared = false ∨ i.layout.shared = true ∧ tls.shared_initial_exec i = ok true) (wide : i.obj.elf32 = false)
    (room : i.off.val + 2 ≤ s.val.length) :
    ∃ t, tls.apply I s i .DescriptorCall = ok (.Ok false, t) ∧ t.val = s.val.setSlice! i.off.val (codes [0x66, 0x90]) := by
  have top : s.val.length ≤ Std.Usize.max := s.property
  obtain ⟨e, add, add_w, e_is⟩ := Straight.plusSize i.off 2#usize (by simp; omega)
  simp only [UScalar.ofNatCore_val_eq] at e_is
  obtain ⟨old, back, cut, copy, put⟩ := paste s (Array.make 2#usize [102#u8, 144#u8]) i.off e (by simp; omega) (by omega)
  refine ⟨_, ?_, put⟩
  rcases gone with static | ⟨shared, exec⟩
  · simp only [tls.apply, tls.apply_descriptor_call, static, wide, add, add_w, cut, copy, lift, bind_ok, bind_tc_ok, uncurry, Bool.false_eq_true, ite_false]
  · simp only [tls.apply, tls.apply_descriptor_call, shared, exec, wide, add, add_w, cut, copy, lift, bind_ok, bind_tc_ok, uncurry, Bool.false_eq_true, ite_true, ite_false]

/-- Where the descriptor stays, its call does too. -/
theorem descriptor_call_kept (I : Bool) (s : Slice Std.U8) (i : ApplyInput (σ := σ)) (shared : i.layout.shared = true) (exec : tls.shared_initial_exec i = ok false) :
    tls.apply I s i .DescriptorCall = ok (.Ok false, s) := by
  simp only [tls.apply, tls.apply_descriptor_call, shared, exec, bind_ok, bind_tc_ok, Bool.false_eq_true, ite_true, ite_false]

#print axioms initial_exec
#print axioms descriptor
#print axioms descriptor_scan
#print axioms descriptor_call
#print axioms descriptor_call_kept

end Apply
