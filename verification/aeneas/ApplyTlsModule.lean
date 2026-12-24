import ApplyTlsWritten

/-! A local-dynamic access asks for the start of the module's block. The
replacement computes it from the thread pointer. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
open LinkReference.TlsLower
set_option linter.unusedSimpArgs false

namespace Apply
variable {σ : Type} [Foreign σ] [ForeignCalls σ]

/-- `sub $gap,%rax` -/
def sub (gap : Nat) : List Nat := [0x48, 0x2d] ++ (List.range 4).map fun i => gap / 256 ^ i % 256

theorem sub_codes (gap : Nat) : codes (sub gap) = [72#u8, 45#u8] ++ little 4 gap := by
  have b (n : Nat) : byte (n % 256) = byte n := by
    apply (UScalar.eq_equiv_bv_eq _ _).mpr
    exact BitVec.eq_of_toNat_eq (by simp [byte])
  simp only [codes, sub, List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons, List.map_nil, b, little, Nat.pow_zero,
    Nat.div_one, Nat.pow_one, Nat.div_div_eq_div_mul]
  rfl

/-- The call that belongs to a local-dynamic access, and its replacement. -/
theorem ld_shape {l : List Std.U8} {p gap : Nat} {f : Form} {c : Callee}
    (h : subForm gap (ahead l p 3) (next l (p + 4) 15) = some (f, c)) :
    Lea l p ∧ gap < 2 ^ 31 ∧
    (largeCall (next l (p + 4) 15) = true ∧ f = ⟨3, loadTP ++ sub gap ++ [0x0f, 0x1f, 0x80, 0, 0, 0, 0], none⟩ ∨
     Has l (p + 4) 0xe8 ∧ c.delta = 5 ∧ f = (if gap = 0 then ⟨3, [0x66, 0x66, 0x66] ++ loadTP, none⟩ else ⟨3, [0x31, 0xc0, 0x64, 0x48, 0x8b, 0] ++ sub gap, none⟩) ∨
     Has l (p + 4) 0xff ∧ Has l (p + 5) 0x15 ∧ c.delta = 6 ∧
       f = (if gap = 0 then ⟨3, [0x66, 0x66, 0x66, 0x66] ++ loadTP, none⟩ else ⟨3, [0x48, 0x31, 0xc0, 0x64, 0x48, 0x8b, 0] ++ sub gap, none⟩)) := by
  have first_ (k n : Nat) (lt : k < n) (few : n ≤ 15) {x : List Nat} (e : (next l (p + 4) 15).take n = x) : (l[p + 4 + k]?).map (·.val) = x[k]? := by
    rw [← e, List.getElem?_take_of_lt lt, next_at l (p + 4) 15 k (by omega)]
  unfold subForm at h
  simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at h
  split at h
  · simp at h
  rename_i ok_
  rw [not_or, not_not] at ok_
  obtain ⟨before, low⟩ := ok_
  obtain ⟨le, has, _⟩ := before_field before rfl (by decide)
  have h0 := has 0 (by decide); have h1 := has 1 (by decide); have h2 := has 2 (by decide)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2
  refine ⟨⟨le, h0, by rwa [show p - 3 + 1 = p - 2 by omega] at h1, by rwa [show p - 3 + 2 = p - 1 by omega] at h2⟩, by omega, ?_⟩
  split at h
  · rename_i large; exact .inl ⟨large, (Prod.mk.inj (Option.some.inj h)).1.symm⟩
  rename_i large
  by_cases zero : gap = 0
  · simp only [zero, beq_self_eq_true, ite_true, ldForm, before, bne_self_eq_false, Bool.false_eq_true, ite_false] at h ⊢
    split at h
    · rename_i e; exact .inr (.inl ⟨has_of (first_ 0 1 (by decide) (by decide) (by simpa using e)), (Prod.mk.inj (Option.some.inj h)).2 ▸ rfl, (Prod.mk.inj (Option.some.inj h)).1.symm⟩)
    · split at h
      · rename_i e
        exact .inr (.inr ⟨has_of (first_ 0 2 (by decide) (by decide) (by simpa using e)), has_of (first_ 1 2 (by decide) (by decide) (by simpa using e)), (Prod.mk.inj (Option.some.inj h)).2 ▸ rfl,
          (Prod.mk.inj (Option.some.inj h)).1.symm⟩)
      · simp [large] at h
  · simp only [beq_iff_eq, zero, ite_false] at h ⊢
    split at h
    · rename_i e; exact .inr (.inl ⟨has_of (first_ 0 1 (by decide) (by decide) e), (Prod.mk.inj (Option.some.inj h)).2 ▸ rfl, (Prod.mk.inj (Option.some.inj h)).1.symm⟩)
    · split at h
      · rename_i e
        exact .inr (.inr ⟨has_of (first_ 0 2 (by decide) (by decide) e), has_of (first_ 1 2 (by decide) (by decide) e), (Prod.mk.inj (Option.some.inj h)).2 ▸ rfl,
          (Prod.mk.inj (Option.some.inj h)).1.symm⟩)
      · simp at h

/-- The scanner names the kind of the call. -/
theorem ld_form (s : Slice Std.U8) (at_ : Std.U64) {gap : Nat} {f : Form} {c : Callee}
    (h : subForm gap (ahead s.val at_.val 3) (next s.val (at_.val + 4) 15) = some (f, c)) (inside : at_.val + c.delta + 4 ≤ s.val.length) :
    (bald_reloc_scan.tlsld_form s at_ = ok (some .Large) ∧ f = ⟨3, loadTP ++ sub gap ++ [0x0f, 0x1f, 0x80, 0, 0, 0, 0], none⟩) ∨
    (bald_reloc_scan.tlsld_form s at_ = ok (some .Direct) ∧
      f = (if gap = 0 then ⟨3, [0x66, 0x66, 0x66] ++ loadTP, none⟩ else ⟨3, [0x31, 0xc0, 0x64, 0x48, 0x8b, 0] ++ sub gap, none⟩)) ∨
    (bald_reloc_scan.tlsld_form s at_ = ok (some .Indirect) ∧
      f = (if gap = 0 then ⟨3, [0x66, 0x66, 0x66, 0x66] ++ loadTP, none⟩ else ⟨3, [0x48, 0x31, 0xc0, 0x64, 0x48, 0x8b, 0] ++ sub gap, none⟩)) := by
  have top : s.val.length ≤ Std.Usize.max := s.property
  obtain ⟨⟨start, l3, l2, l1⟩, _, shape⟩ := ld_shape h
  have after : at_.val + 9 ≤ s.val.length := by
    rcases shape with ⟨large, _⟩ | ⟨_, d, _⟩ | ⟨_, _, d, _⟩
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, b6⟩ := large_call large; have := b6.lt; omega
    · omega
    · omega
  obtain ⟨o, o_eq, o_is⟩ := index (by omega : at_.val + 4 ≤ s.val.length) top
  rw [← o_is] at h inside start l3 l2 l1 shape after
  obtain ⟨e, add5, add5_w, e_is⟩ := Straight.plusSize o 5#usize (by simp; omega)
  obtain ⟨a, sub3, sub3_w, a_is⟩ := Straight.minusSize o 3#usize (by simp; omega)
  obtain ⟨b, add4, add4_w, b_is⟩ := Straight.plusSize o 4#usize (by simp; omega)
  obtain ⟨d, add6, add6_w, d_is⟩ := Straight.plusSize o 6#usize (by simp; omega)
  obtain ⟨g, add9, add9_w, g_is⟩ := Straight.plusSize o 9#usize (by simp; omega)
  simp only [UScalar.ofNatCore_val_eq] at a_is b_is d_is e_is g_is
  obtain ⟨w, cut, w_is⟩ := range s a o (by omega) (by omega)
  have lea : w.val = (Array.make 3#usize [72#u8, 141#u8, 61#u8]).val := by
    rw [w_is, a_is, view _ _ _ (by omega), show o.val - (o.val - 3) = 3 by omega]
    have l2 : Has s.val (o.val - 3 + 1) 0x8d := by rwa [show o.val - 3 + 1 = o.val - 2 by omega]
    have l1 : Has s.val (o.val - 3 + 2) 0x3d := by rwa [show o.val - 3 + 2 = o.val - 1 by omega]
    change [s.val[o.val - 3 + 0]?.getD 0#u8, s.val[o.val - 3 + 1]?.getD 0#u8, s.val[o.val - 3 + 2]?.getD 0#u8] = _
    rw [Nat.add_zero, l3.same, l2.same, l1.same]; rfl
  have low : ¬ o < 3#usize := by simp [UScalar.lt_equiv]; omega
  have high : ¬ e > Slice.len s := by simp [UScalar.lt_equiv]; omega
  have nine : g ≤ Slice.len s := by simp [UScalar.le_equiv]; omega
  have two (n k : Nat) (u : Has s.val (o.val + 4) n) (v : Has s.val (o.val + 5) k) :
      ∃ r, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s {start := b, «end» := d} = ok r ∧ r.val = [byte n, byte k] := by
    obtain ⟨r, run, is⟩ := range s b d (by omega) (by omega)
    refine ⟨r, run, ?_⟩
    rw [is, b_is, view _ _ _ (by omega), show d.val - (o.val + 4) = 2 by omega]
    change [s.val[o.val + 4 + 0]?.getD 0#u8, s.val[o.val + 4 + 1]?.getD 0#u8] = _
    rw [Nat.add_zero, u.same, Has.same v]
  rcases shape with ⟨large, form⟩ | ⟨b0, _, form⟩ | ⟨b0, b1, ten, form⟩
  · refine .inl ⟨?_, form⟩
    obtain ⟨run, long⟩ := large_model s o large
    obtain ⟨_, _, _, _, b0, b1, _⟩ := large_call large
    obtain ⟨j, add10, add10_w, j_is⟩ := Straight.plusSize o 10#usize (by simp; omega)
    simp only [UScalar.ofNatCore_val_eq] at j_is
    have ten : j ≤ Slice.len s := by simp [UScalar.le_equiv]; omega
    obtain ⟨r, cut', r_is⟩ := two _ _ b0 b1
    have ne : byte 0x48 ≠ 232#u8 := by decide
    have no : r.val ≠ (Array.make 2#usize [255#u8, 21#u8]).val := by rw [r_is]; decide
    simp only [bald_reloc_scan.tlsld_form, o_eq, low, add5, add5_w, high, sub3, sub3_w, cut, Stub.differ, Stub.equal, lea, add4, add4_w, b0.read b b_is, ne, add10, add10_w, ten, add6, add6_w, cut',
      no, run, lift, bind_ok, bind_tc_ok, ne_eq, not_true_eq_false, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]
  · refine .inr (.inl ⟨?_, form⟩)
    have eq : byte 0xe8 = 232#u8 := rfl
    simp only [bald_reloc_scan.tlsld_form, o_eq, low, add5, add5_w, high, sub3, sub3_w, cut, Stub.differ, lea, add4, add4_w, b0.read b b_is, eq, add9, add9_w, nine,
      lift, bind_ok, bind_tc_ok, ne_eq, not_true_eq_false, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]
  · refine .inr (.inr ⟨?_, form⟩)
    obtain ⟨j, add10, add10_w, j_is⟩ := Straight.plusSize o 10#usize (by simp; omega)
    simp only [UScalar.ofNatCore_val_eq] at j_is
    have ten : j ≤ Slice.len s := by simp [UScalar.le_equiv]; omega
    obtain ⟨r, cut', r_is⟩ := two _ _ b0 b1
    have ne : byte 0xff ≠ 232#u8 := by decide
    have yes : r.val = (Array.make 2#usize [255#u8, 21#u8]).val := by rw [r_is]; rfl
    simp only [bald_reloc_scan.tlsld_form, o_eq, low, add5, add5_w, high, sub3, sub3_w, cut, Stub.differ, Stub.equal, lea, add4, add4_w, b0.read b b_is, ne, add10, add10_w, ten, add6, add6_w, cut',
      yes, lift, bind_ok, bind_tc_ok, ne_eq, not_true_eq_false, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]

/-- One paste and a number behind it. -/
private theorem subtract {n : Std.Usize} (s : Slice Std.U8) (head : Std.Array Std.U8 n) (a b : Std.Usize) (v : Std.U32) (size : b.val = a.val + n.val)
    (room : b.val + 4 ≤ s.val.length) :
    ∃ old back u, core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s {start := a, «end» := b} = ok (old, back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 old head.to_slice = ok head.to_slice ∧
      bald_binary_read.endian.ByteOrder.put_at.default (bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
        U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) (back head.to_slice) b v = ok u ∧
      u.val = s.val.setSlice! a.val (head.val ++ little 4 v.val) := by
  obtain ⟨old, back, cut, copy, put⟩ := paste s head a b size (by omega)
  obtain ⟨u, run, is⟩ := put32 (back _) b v (by rw [put, edited_length]; omega)
  exact ⟨old, back, u, cut, copy, run, by rw [is, put, join _ _ _ _ _ (by rw [head.property]; omega)]⟩

/-- What the applier subtracts from the thread pointer. -/
def Gap (i : ApplyInput (σ := σ)) (gap : Nat) : Prop :=
  i.layout.lld = true ∧ gap ≠ 0 ∧ i.thread_pointer.val - i.dynamic_thread_pointer.val = gap ∨ i.layout.lld = false ∧ gap = 0

omit [ForeignCalls σ] in
/-- For lld the code counts from the start of the block, unless its size needs more than a `sub`. -/
theorem counted {i : ApplyInput (σ := σ)} {gap : Nat} (mode : Gap i gap) (low : gap < 2 ^ 31) :
    tls.counts_from_thread_pointer i = ok (!i.layout.lld) := by
  unfold tls.counts_from_thread_pointer
  rcases mode with ⟨lld, _, far⟩ | ⟨gnu, _⟩
  · obtain ⟨k, _, run_w, k_is⟩ := Straight.minusI64 i.thread_pointer i.dynamic_thread_pointer (by omega) (by omega)
    have near : ¬ k > core.convert.num.FromI64I32.from core.num.I32.MAX := by
      have most : (core.convert.num.FromI64I32.from core.num.I32.MAX : Std.I64).val = 2 ^ 31 - 1 := by rfl
      rw [gt_iff_lt, IScalar.lt_equiv, most]; omega
    have run_w' : core.num.I64.wrapping_sub i.thread_pointer i.dynamic_thread_pointer = k := run_w
    simp only [lld, run_w', near, lift, bind_ok, ite_true, decide_false, Bool.not_true]
  · simp only [gnu, Bool.false_eq_true, ite_false, Bool.not_false]

theorem local_dynamic (I : Bool) (s : Slice Std.U8) (i : ApplyInput (σ := σ)) (static : i.layout.shared = false) (wide : i.obj.elf32 = false)
    {gap : Nat} (mode : Gap i gap) {f : Form} {c : Callee}
    (form : subForm gap (ahead i.src.val i.rela.r_offset.val 3) (next i.src.val (i.rela.r_offset.val + 4) 15) = some (f, c))
    (inside : i.rela.r_offset.val + c.delta + 4 ≤ i.src.val.length) (start : 3 ≤ i.off.val) (big : Roomy s)
    (room : i.off.val + f.code.length ≤ s.val.length + 3) :
    ∃ t, tls.apply I s i .LocalDynamic = ok (.Ok true, t) ∧ t.val = s.val.setSlice! (i.off.val - 3) (codes f.code) := by
  have top : s.val.length ≤ Std.Usize.max := s.property
  obtain ⟨_, low, _⟩ := ld_shape form
  have direct := counted mode low
  obtain ⟨n, size, n_is⟩ : ∃ n : Std.U32, ((i.layout.lld = true ∧ ∃ k, i.thread_pointer - i.dynamic_thread_pointer = ok k ∧
      Std.I64.wrapping_sub i.thread_pointer i.dynamic_thread_pointer = k ∧ IScalar.hcast .U32 k = n) ∨ i.layout.lld = false ∧ 0#u32 = n) ∧ n.val = gap := by
    rcases mode with ⟨lld, _, far⟩ | ⟨gnu, rfl⟩
    · obtain ⟨k, run, run_w, k_is⟩ := Straight.minusI64 i.thread_pointer i.dynamic_thread_pointer (by omega) (by omega)
      refine ⟨IScalar.hcast .U32 k, .inl ⟨lld, k, run, run_w, rfl⟩, ?_⟩
      rw [(Is.self k).word32, k_is, far, CoreLink.Patch.word]; omega
    · exact ⟨0#u32, .inr ⟨gnu, rfl⟩, rfl⟩
  rcases ld_form i.src i.rela.r_offset form inside with ⟨run, rfl⟩ | ⟨run, form⟩ | ⟨run, form⟩
  · change i.off.val + 22 ≤ s.val.length + 3 at room
    obtain ⟨a, sub3, sub3_w, a_is⟩ := Straight.minusSize i.off 3#usize (by simp; omega)
    obtain ⟨b, add8, add8_w, b_is⟩ := Straight.plusSize i.off 8#usize (by simp; omega)
    obtain ⟨d, add12, add12_w, d_is⟩ := Straight.plusSize i.off 12#usize (by simp; omega)
    obtain ⟨e, add19, add19_w, e_is⟩ := Straight.plusSize i.off 19#usize (by simp; omega)
    simp only [UScalar.ofNatCore_val_eq] at a_is b_is d_is e_is
    obtain ⟨old, back, u, cut, copy, put, u_is⟩ := subtract s tls.apply_local_dynamic.LE_3 a b n (by simp; omega) (by omega)
    obtain ⟨old', back', cut', copy', put'⟩ := paste u tls.apply_local_dynamic.NOPL d e (by simp; omega) (by rw [u_is, edited_length]; omega)
    have eleven : tls.apply_local_dynamic.LE_3.val.length = 11 := tls.apply_local_dynamic.LE_3.property
    have parts : tls.apply_local_dynamic.LE_3.val ++ little 4 gap ++ tls.apply_local_dynamic.NOPL.val =
        codes (loadTP ++ sub gap ++ [0x0f, 0x1f, 0x80, 0, 0, 0, 0]) := by
      unfold tls.apply_local_dynamic.LE_3 tls.apply_local_dynamic.NOPL
      rw [codes, List.map_append, List.map_append, ← codes, ← codes, ← codes, sub_codes]; rfl
    refine ⟨_, ?_, by rw [put', u_is, n_is, a_is, join _ _ _ _ _ (by simp only [List.length_append, eleven, little_length]; omega), parts]⟩
    rcases size with ⟨lld, k, minus, minus_w, k_is⟩ | ⟨gnu, zero⟩
    · simp only [tls.apply, tls.apply_local_dynamic, static, direct, lld, minus, minus_w, k_is, run, sub3, sub3_w, add8, add8_w, cut, copy, put, add12, add12_w, add19, add19_w, cut', copy', lift, bind_ok, bind_tc_ok, uncurry, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ite_true, ite_false]
    · simp only [tls.apply, tls.apply_local_dynamic, static, direct, gnu, zero, run, sub3, sub3_w, add8, add8_w, cut, copy, put, add12, add12_w, add19, add19_w, cut', copy', lift, bind_ok, bind_tc_ok, uncurry, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ite_true, ite_false]
  · rcases mode with ⟨lld, zero, _⟩ | ⟨gnu, rfl⟩
    · rw [ite_eq_right zero] at form; subst form
      change i.off.val + 12 ≤ s.val.length + 3 at room
      obtain ⟨a, sub3, sub3_w, a_is⟩ := Straight.minusSize i.off 3#usize (by simp; omega)
      obtain ⟨b, add5, add5_w, b_is⟩ := Straight.plusSize i.off 5#usize (by simp; omega)
      simp only [UScalar.ofNatCore_val_eq] at a_is b_is
      obtain ⟨old, back, u, cut, copy, put, u_is⟩ := subtract s tls.apply_local_dynamic.LE_1 a b n (by simp; omega) (by omega)
      have parts : tls.apply_local_dynamic.LE_1.val ++ little 4 gap = codes ([0x31, 0xc0, 0x64, 0x48, 0x8b, 0] ++ sub gap) := by
        unfold tls.apply_local_dynamic.LE_1
        rw [codes, List.map_append, ← codes, ← codes, sub_codes]; rfl
      refine ⟨u, ?_, by rw [u_is, n_is, a_is, parts]⟩
      obtain ⟨k, minus, minus_w, k_is⟩ : ∃ k, i.thread_pointer - i.dynamic_thread_pointer = ok k ∧
          Std.I64.wrapping_sub i.thread_pointer i.dynamic_thread_pointer = k ∧ IScalar.hcast .U32 k = n := by
        rcases size with ⟨_, h⟩ | ⟨no, _⟩
        · exact h
        · rw [lld] at no; cases no
      simp only [tls.apply, tls.apply_local_dynamic, static, direct, lld, minus, minus_w, k_is, run, sub3, sub3_w, add5, add5_w, cut, copy, put, lift, bind_ok, bind_tc_ok, uncurry, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ite_true, ite_false]
    · rw [ite_eq_left rfl] at form; subst form
      change i.off.val + 12 ≤ s.val.length + 3 at room
      obtain ⟨a, sub3, sub3_w, a_is⟩ := Straight.minusSize i.off 3#usize (by simp; omega)
      obtain ⟨b, add10, add10_w, b_is⟩ := Straight.plusSize i.off 10#usize (by unfold Roomy at big; simp; omega)
      simp only [UScalar.ofNatCore_val_eq] at a_is b_is
      obtain ⟨b', less, less_w, b'_is⟩ := Straight.minusSize b (core.convert.num.FromUsizeBool.from true) (by simp [core.convert.num.FromUsizeBool.from]; scalar_tac)
      replace b'_is : b'.val = i.off.val + 9 := by rw [b'_is, b_is]; simp [core.convert.num.FromUsizeBool.from]
      obtain ⟨w, view_, w_is⟩ := Stub.tail tls.apply_local_dynamic.LE.to_slice (core.convert.num.FromUsizeBool.from true)
        (by simp [core.convert.num.FromUsizeBool.from])
      have parts : w.val = codes ([0x66, 0x66, 0x66] ++ loadTP) := by
        rw [w_is]; unfold tls.apply_local_dynamic.LE; simp [core.convert.num.FromUsizeBool.from, Array.to_slice, codes, loadTP]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have view' : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8))
          tls.apply_local_dynamic.LE {start := core.convert.num.FromUsizeBool.from true} = ok w := view_
      obtain ⟨old, back, cut, copy, put⟩ := copy s w a b' (by omega) (by rw [parts]; simp [codes, loadTP]; omega) (by omega)
      refine ⟨_, ?_, by rw [put, a_is, parts]⟩
      simp only [tls.apply, tls.apply_local_dynamic, static, direct, wide, gnu, run, sub3, sub3_w, add10, add10_w, less, less_w, view', cut, copy, lift, bind_ok, bind_tc_ok, uncurry, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ite_true, ite_false]
  · rcases mode with ⟨lld, zero, _⟩ | ⟨gnu, rfl⟩
    · rw [ite_eq_right zero] at form; subst form
      change i.off.val + 13 ≤ s.val.length + 3 at room
      obtain ⟨a, sub3, sub3_w, a_is⟩ := Straight.minusSize i.off 3#usize (by simp; omega)
      obtain ⟨b, add6, add6_w, b_is⟩ := Straight.plusSize i.off 6#usize (by simp; omega)
      simp only [UScalar.ofNatCore_val_eq] at a_is b_is
      obtain ⟨old, back, u, cut, copy, put, u_is⟩ := subtract s tls.apply_local_dynamic.LE_2 a b n (by simp; omega) (by omega)
      have parts : tls.apply_local_dynamic.LE_2.val ++ little 4 gap = codes ([0x48, 0x31, 0xc0, 0x64, 0x48, 0x8b, 0] ++ sub gap) := by
        unfold tls.apply_local_dynamic.LE_2
        rw [codes, List.map_append, ← codes, ← codes, sub_codes]; rfl
      refine ⟨u, ?_, by rw [u_is, n_is, a_is, parts]⟩
      obtain ⟨k, minus, minus_w, k_is⟩ : ∃ k, i.thread_pointer - i.dynamic_thread_pointer = ok k ∧
          Std.I64.wrapping_sub i.thread_pointer i.dynamic_thread_pointer = k ∧ IScalar.hcast .U32 k = n := by
        rcases size with ⟨_, h⟩ | ⟨no, _⟩
        · exact h
        · rw [lld] at no; cases no
      simp only [tls.apply, tls.apply_local_dynamic, static, direct, lld, minus, minus_w, k_is, run, sub3, sub3_w, add6, add6_w, cut, copy, put, lift, bind_ok, bind_tc_ok, uncurry, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ite_true, ite_false]
    · rw [ite_eq_left rfl] at form; subst form
      change i.off.val + 13 ≤ s.val.length + 3 at room
      obtain ⟨a, sub3, sub3_w, a_is⟩ := Straight.minusSize i.off 3#usize (by simp; omega)
      obtain ⟨b, add10, add10_w, b_is⟩ := Straight.plusSize i.off 10#usize (by unfold Roomy at big; simp; omega)
      simp only [UScalar.ofNatCore_val_eq] at a_is b_is
      obtain ⟨b', less, less_w, b'_is⟩ := Straight.minusSize b (core.convert.num.FromUsizeBool.from false) (by simp [core.convert.num.FromUsizeBool.from])
      replace b'_is : b'.val = i.off.val + 10 := by rw [b'_is, b_is]; simp [core.convert.num.FromUsizeBool.from]
      obtain ⟨w, view_, w_is⟩ := Stub.tail tls.apply_local_dynamic.LE.to_slice (core.convert.num.FromUsizeBool.from false)
        (by simp [core.convert.num.FromUsizeBool.from])
      have parts : w.val = codes ([0x66, 0x66, 0x66, 0x66] ++ loadTP) := by
        rw [w_is]; unfold tls.apply_local_dynamic.LE; simp [core.convert.num.FromUsizeBool.from, Array.to_slice, codes, loadTP]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have view' : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8))
          tls.apply_local_dynamic.LE {start := core.convert.num.FromUsizeBool.from false} = ok w := view_
      obtain ⟨old, back, cut, copy, put⟩ := copy s w a b' (by omega) (by rw [parts]; simp [codes, loadTP]; omega) (by omega)
      refine ⟨_, ?_, by rw [put, a_is, parts]⟩
      simp only [tls.apply, tls.apply_local_dynamic, static, direct, wide, gnu, run, sub3, sub3_w, add10, add10_w, less, less_w, view', cut, copy, lift, bind_ok, bind_tc_ok, uncurry, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ite_true, ite_false]

#print axioms local_dynamic

end Apply
