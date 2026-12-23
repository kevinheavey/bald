import ApplyEdit

/-! Thread-local accesses become the reference's local-exec code. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
open LinkReference.TlsLower
set_option linter.unusedSimpArgs false

namespace Apply
variable {σ : Type} [Foreign σ] [ForeignCalls σ]

/-- `dst[a..b].copy_from_slice(&bytes)` for a fixed array. -/
theorem paste {n : Std.Usize} (s : Slice Std.U8) (x : Std.Array Std.U8 n) (a b : Std.Usize) (size : b.val = a.val + n.val)
    (room : b.val ≤ s.val.length) :
    ∃ old back, core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s
        {start := a, «end» := b} = ok (old, back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 old x.to_slice = ok x.to_slice ∧
      (back x.to_slice).val = s.val.setSlice! a.val x.val := by
  have val : x.to_slice.val = x.val := by simp [Array.to_slice]
  have := copy s x.to_slice a b (by omega) (by rw [val, x.property]; omega) room
  rwa [val] at this

/-- The code of a general-dynamic access and the field in it. -/
def gdSmall (load : Bool) : Form := ⟨4, loadTP ++ (if load then [0x48, 0x03, 0x05, 0, 0, 0, 0] else addOffset), some 12⟩
def gdLarge (load : Bool) : Form :=
  ⟨3, loadTP ++ (if load then [0x48, 0x03, 0x05, 0, 0, 0, 0] else addOffset) ++ [0x66, 0x0f, 0x1f, 0x44, 0, 0], some 12⟩

theorem gd_small (s : Slice Std.U8) (off : Std.Usize) (load : Bool) (start : 4 ≤ off.val) (room : off.val + 12 ≤ s.val.length)
    (v : Std.U32) {x : Int} (is : v.val = CoreLink.Patch.word 4 x) :
    ∃ t e u, tls.write_general_dynamic s off false (.Small, load) = ok t ∧ off + 8#usize = ok e ∧ Std.Usize.wrapping_add off 8#usize = e ∧
      bald_binary_read.endian.ByteOrder.put_at.default (bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
        U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) t e v = ok u ∧
      u.val = replaced s.val (gdSmall load) off.val x := by
  have top : s.val.length ≤ Std.Usize.max := s.property
  obtain ⟨a, sub, sub_w, a_is⟩ := Straight.minusSize off 4#usize (by simp; omega)
  obtain ⟨e, add, add_w, e_is⟩ := Straight.plusSize off 8#usize (by simp; omega)
  simp only [UScalar.ofNatCore_val_eq] at a_is e_is
  have main (op modrm : Std.U8) (tail : List Nat) (bytes : codes tail = [op, modrm]) : ∃ old back u,
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s {start := a, «end» := e} = ok (old, back) ∧
      (let w := (Array.make 12#usize [100#u8, 72#u8, 139#u8, 4#u8, 37#u8, 0#u8, 0#u8, 0#u8, 0#u8, 72#u8, op, modrm]).to_slice
       core.slice.Slice.copy_from_slice core.marker.CopyU8 old w = ok w ∧
       bald_binary_read.endian.ByteOrder.put_at.default (bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
        U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) (back w) e v = ok u) ∧
      u.val = (s.val.setSlice! (off.val - 4) (codes (loadTP ++ 0x48 :: tail ++ [0, 0, 0, 0]))).setSlice! (off.val - 4 + 12)
        (little 4 (CoreLink.Patch.word 4 x)) := by
    obtain ⟨old, back, cut, copy, put⟩ := paste s (Array.make 12#usize [100#u8, 72#u8, 139#u8, 4#u8, 37#u8, 0#u8, 0#u8, 0#u8, 0#u8, 72#u8,
      op, modrm]) a e (by simp; omega) (by omega)
    obtain ⟨u, run, u_is⟩ := put32 (back _) e v (by rw [put, edited_length]; omega)
    refine ⟨old, back, u, cut, ⟨copy, run⟩, ?_⟩
    have two : tail.length = 2 := by have := congrArg List.length bytes; simpa [codes] using this
    have split : codes (loadTP ++ 0x48 :: tail ++ [0, 0, 0, 0]) = codes (loadTP ++ 0x48 :: tail) ++ (codes [0, 0, 0, 0] ++ []) := by
      simp [codes]
    have head : codes (loadTP ++ 0x48 :: tail) = [100#u8, 72#u8, 139#u8, 4#u8, 37#u8, 0#u8, 0#u8, 0#u8, 0#u8, 72#u8, op, modrm] := by
      rw [← bytes]; rfl
    rw [u_is, put, is, a_is, join _ _ _ _ _ (by simp; omega), split,
      overlay _ _ _ _ _ _ _ (by simp [codes, loadTP, two]) (by simp [codes, little_length]), head, List.append_nil]
    rfl
  cases load
  · obtain ⟨old, back, u, cut, ⟨copy, run⟩, u_is⟩ := main 141#u8 128#u8 [0x8d, 0x80] rfl
    exact ⟨_, e, u, by simp only [tls.write_general_dynamic, sub, sub_w, add, add_w, cut, copy, Bool.false_eq_true, ite_false, bind_ok, bind_tc_ok, lift, uncurry],
      add, add_w, run, u_is⟩
  · obtain ⟨old, back, u, cut, ⟨copy, run⟩, u_is⟩ := main 3#u8 5#u8 [0x03, 0x05] rfl
    exact ⟨_, e, u, by simp only [tls.write_general_dynamic, sub, sub_w, add, add_w, cut, copy, Bool.false_eq_true, ite_true, ite_false, bind_ok, bind_tc_ok, lift, uncurry],
      add, add_w, run, u_is⟩

theorem gd_large (s : Slice Std.U8) (off : Std.Usize) (load : Bool) (start : 3 ≤ off.val) (room : off.val + 19 ≤ s.val.length)
    (v : Std.U32) {x : Int} (is : v.val = CoreLink.Patch.word 4 x) :
    ∃ t e u, tls.write_general_dynamic s off false (.Large, load) = ok t ∧ off + 9#usize = ok e ∧ Std.Usize.wrapping_add off 9#usize = e ∧
      bald_binary_read.endian.ByteOrder.put_at.default (bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
        U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) t e v = ok u ∧
      u.val = replaced s.val (gdLarge load) off.val x := by
  have top : s.val.length ≤ Std.Usize.max := s.property
  obtain ⟨a, sub, sub_w, a_is⟩ := Straight.minusSize off 3#usize (by simp; omega)
  obtain ⟨b, add6, add6_w, b_is⟩ := Straight.plusSize off 6#usize (by simp; omega)
  obtain ⟨c, add9, add9_w, c_is⟩ := Straight.plusSize off 9#usize (by simp; omega)
  obtain ⟨d, add13, add13_w, d_is⟩ := Straight.plusSize off 13#usize (by simp; omega)
  obtain ⟨e, add19, add19_w, e_is⟩ := Straight.plusSize off 19#usize (by simp; omega)
  simp only [UScalar.ofNatCore_val_eq] at a_is b_is c_is d_is e_is
  obtain ⟨old1, back1, cut1, copy1, put1⟩ := paste s tls.write_general_dynamic.MOV_FS a b (by simp; omega) (by omega)
  have main (op modrm : Std.U8) (tail : List Nat) (bytes : codes tail = [op, modrm]) : ∃ old2 back2 old3 back3 u,
      (let one := back1 tls.write_general_dynamic.MOV_FS.to_slice
       let w := (Array.make 3#usize [72#u8, op, modrm]).to_slice
       core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) one {start := b, «end» := c} = ok (old2, back2) ∧
       core.slice.Slice.copy_from_slice core.marker.CopyU8 old2 w = ok w ∧
       core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) (back2 w) {start := d, «end» := e} = ok (old3, back3) ∧
       core.slice.Slice.copy_from_slice core.marker.CopyU8 old3 tls.write_general_dynamic.NOPW.to_slice = ok tls.write_general_dynamic.NOPW.to_slice) ∧
      bald_binary_read.endian.ByteOrder.put_at.default (bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
        U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) (back3 tls.write_general_dynamic.NOPW.to_slice) c v = ok u ∧
      u.val = (s.val.setSlice! (off.val - 3) (codes (loadTP ++ 0x48 :: tail ++ [0, 0, 0, 0] ++ [0x66, 0x0f, 0x1f, 0x44, 0, 0]))).setSlice! (off.val - 3 + 12)
        (little 4 (CoreLink.Patch.word 4 x)) := by
    obtain ⟨old2, back2, cut2, copy2, put2⟩ := paste (back1 tls.write_general_dynamic.MOV_FS.to_slice) (Array.make 3#usize [72#u8, op, modrm]) b c
      (by simp; omega) (by rw [put1, edited_length]; omega)
    obtain ⟨old3, back3, cut3, copy3, put3⟩ := paste (back2 _) tls.write_general_dynamic.NOPW d e
      (by simp; omega) (by rw [put2, edited_length, put1, edited_length]; omega)
    obtain ⟨u, run, u_is⟩ := put32 (back3 _) c v (by rw [put3, edited_length, put2, edited_length, put1, edited_length]; omega)
    refine ⟨old2, back2, old3, back3, u, ⟨cut2, copy2, cut3, copy3⟩, run, ?_⟩
    have two : tail.length = 2 := by have := congrArg List.length bytes; simpa [codes] using this
    have split : codes (loadTP ++ 0x48 :: tail ++ [0, 0, 0, 0] ++ [0x66, 0x0f, 0x1f, 0x44, 0, 0]) =
        codes (loadTP ++ 0x48 :: tail) ++ (codes [0, 0, 0, 0] ++ codes [0x66, 0x0f, 0x1f, 0x44, 0, 0]) := by simp [codes]
    have head : codes (loadTP ++ 0x48 :: tail) = tls.write_general_dynamic.MOV_FS.val ++ (Array.make 3#usize [72#u8, op, modrm]).val := by
      unfold tls.write_general_dynamic.MOV_FS
      change codes loadTP ++ byte 0x48 :: codes tail = _
      rw [bytes]; rfl
    have nine : tls.write_general_dynamic.MOV_FS.val.length = 9 := tls.write_general_dynamic.MOV_FS.property
    have nop : codes [0x66, 0x0f, 0x1f, 0x44, 0, 0] = tls.write_general_dynamic.NOPW.val := by
      unfold tls.write_general_dynamic.NOPW; rfl
    rw [u_is, put3, put2, put1, is, a_is, join_before _ _ _ c.val d.val (by rw [little_length]; omega),
      join _ _ _ (off.val - 3) b.val (by rw [nine]; omega),
      join _ _ _ _ _ (by rw [List.length_append, nine]; simp; omega), split,
      overlay _ _ _ _ _ _ _ (by simp [codes, loadTP, two]) (by simp [codes, little_length]), head, nop]
  cases load
  · obtain ⟨old2, back2, old3, back3, u, ⟨cut2, copy2, cut3, copy3⟩, run, u_is⟩ := main 141#u8 128#u8 [0x8d, 0x80] rfl
    exact ⟨_, c, u, by simp only [tls.write_general_dynamic, sub, sub_w, add6, add6_w, add9, add9_w, add13, add13_w, add19, add19_w, cut1, copy1, cut2, copy2, cut3, copy3,
      Bool.false_eq_true, ite_false, bind_ok, bind_tc_ok, lift, uncurry], add9, add9_w, run, u_is⟩
  · obtain ⟨old2, back2, old3, back3, u, ⟨cut2, copy2, cut3, copy3⟩, run, u_is⟩ := main 3#u8 5#u8 [0x03, 0x05] rfl
    exact ⟨_, c, u, by simp only [tls.write_general_dynamic, sub, sub_w, add6, add6_w, add9, add9_w, add13, add13_w, add19, add19_w, cut1, copy1, cut2, copy2, cut3, copy3,
      ite_true, bind_ok, bind_tc_ok, lift, uncurry], add9, add9_w, run, u_is⟩

/-- `movabs $__tls_get_addr@PLTOFF,%rax; add; call *%rax` after a field at `p`. -/
theorem large_call {l : List Std.U8} {p : Nat} (h : largeCall (next l (p + 4) 15) = true) :
    ∃ rex m, (rex = 0x48 ∨ rex = 0x4c) ∧ m &&& 0xc7 = 0xc0 ∧ Has l (p + 4) 0x48 ∧ Has l (p + 5) 0xb8 ∧ Has l (p + 14) rex ∧
      Has l (p + 15) 0x01 ∧ Has l (p + 16) m ∧ Has l (p + 17) 0xff ∧ Has l (p + 18) 0xd0 := by
  unfold largeCall at h
  split at h
  · rename_i rex m _ eq
    have at_ (k : Nat) (lt : k < 15) : (l[p + 4 + k]?).map (·.val) = _ := (next_at l (p + 4) 15 k lt).symm.trans (congrArg (·[k]?) eq)
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    exact ⟨rex, m, h.1, h.2, has_of (at_ 0 (by decide)), has_of (at_ 1 (by decide)), has_of (at_ 10 (by decide)),
      has_of (at_ 11 (by decide)), has_of (at_ 12 (by decide)), has_of (at_ 13 (by decide)), has_of (at_ 14 (by decide))⟩
  · exact absurd h (by decide)

/-- `rip`-relative, or a register: a masked byte. -/
theorem masked (m k n : Nat) (h : m &&& k = n) :
    (byte m &&& byte k) = byte n := by
  apply (UScalar.eq_equiv_bv_eq _ _).mpr
  change BitVec.ofNat 8 m &&& BitVec.ofNat 8 k = BitVec.ofNat 8 n
  rw [← h, ← BitVec.ofNat_and]

theorem large_model (s : Slice Std.U8) (off : Std.Usize) (h : largeCall (next s.val (off.val + 4) 15) = true) :
    bald_reloc_scan.large_model_call s off = ok true ∧ off.val + 19 ≤ s.val.length := by
  obtain ⟨rex, m, rex_is, m_is, b0, b1, b2, b3, b4, b5, b6⟩ := large_call h
  have top : s.val.length ≤ Std.Usize.max := s.property
  have room := b6.lt
  obtain ⟨e, add19, add19_w, e_is⟩ := Straight.plusSize off 19#usize (by simp; omega)
  obtain ⟨a, add4, add4_w, a_is⟩ := Straight.plusSize off 4#usize (by simp; omega)
  obtain ⟨b, add6, add6_w, b_is⟩ := Straight.plusSize off 6#usize (by simp; omega)
  obtain ⟨c, add14, add14_w, c_is⟩ := Straight.plusSize off 14#usize (by simp; omega)
  obtain ⟨d, add15, add15_w, d_is⟩ := Straight.plusSize off 15#usize (by simp; omega)
  obtain ⟨f, add16, add16_w, f_is⟩ := Straight.plusSize off 16#usize (by simp; omega)
  obtain ⟨g, add17, add17_w, g_is⟩ := Straight.plusSize off 17#usize (by simp; omega)
  simp only [UScalar.ofNatCore_val_eq] at a_is b_is c_is d_is e_is f_is g_is
  have pair {x y : Std.Usize} {n k : Nat} (order : y.val = x.val + 2) (u : Has s.val x.val n) (w : Has s.val (x.val + 1) k) :
      ∃ r, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s {start := x, «end» := y} = ok r ∧
        r.val = [byte n, byte k] := by
    obtain ⟨r, run, is⟩ := range s x y (by omega) (by have := w.lt; omega)
    refine ⟨r, run, ?_⟩
    rw [is, view _ _ _ (by have := w.lt; omega), show y.val - x.val = 2 by omega]
    simp [List.range_succ, show s.val[x.val]? = _ from u, show s.val[x.val + 1]? = _ from w]
  obtain ⟨r1, run1, is1⟩ := pair (x := a) (y := b) (by omega) (a_is ▸ b0) (by rw [a_is]; exact b1)
  obtain ⟨r2, run2, is2⟩ := pair (x := g) (y := e) (by omega) (g_is ▸ b5) (by rw [g_is]; exact b6)
  refine ⟨?_, by omega⟩
  have le : e ≤ Slice.len s := by simp [UScalar.le_equiv]; omega
  have eq1 : r1.val = (Array.make 2#usize [72#u8, 184#u8]).val := by rw [is1]; rfl
  have eq2 : r2.val = (Array.make 2#usize [255#u8, 208#u8]).val := by rw [is2]; rfl
  have last : (byte m &&& 199#u8) = 192#u8 := masked m 199 192 m_is
  have one : byte 1 = 1#u8 := rfl
  rcases rex_is with rfl | rfl
  · have x : byte 72 = ⟨72#8⟩ := rfl
    simp only [bald_reloc_scan.large_model_call, add19, add19_w, le, add4, add4_w, add6, add6_w, run1, Stub.equal, eq1, add14, add14_w, b2.read c c_is, x, add15, add15_w, b3.read d d_is,
      one, add16, add16_w, b4.read f f_is, last, add17, add17_w, run2, eq2, lift, bind_ok, bind_tc_ok, decide_true, ite_true]
  · have x : byte 76 = ⟨76#8⟩ := rfl
    simp only [bald_reloc_scan.large_model_call, add19, add19_w, le, add4, add4_w, add6, add6_w, run1, Stub.equal, eq1, add14, add14_w, b2.read c c_is, x, add15, add15_w, b3.read d d_is,
      one, add16, add16_w, b4.read f f_is, last, add17, add17_w, run2, eq2, lift, bind_ok, bind_tc_ok, decide_true, ite_true]

/-- `lea x(%rip),%rdi` ends at `p`. -/
def Lea (l : List Std.U8) (p : Nat) : Prop := 3 ≤ p ∧ Has l (p - 3) 0x48 ∧ Has l (p - 2) 0x8d ∧ Has l (p - 1) 0x3d

/-- The code around a general-dynamic access, for each replacement. -/
def GdShape (l : List Std.U8) (p : Nat) (f : Form) : Prop :=
  f = gdSmall false ∧ 4 ≤ p ∧ Has l (p - 4) 0x66 ∧
      ((next l (p + 4) 15).take 4 = [0x66, 0x66, 0x48, 0xe8] ∨ (next l (p + 4) 15).take 4 = [0x66, 0x48, 0xff, 0x15]) ∨
    f = gdLarge false ∧ largeCall (next l (p + 4) 15) = true

/-- The reference replaces a general-dynamic access in one of two forms. -/
theorem gd_shape {l : List Std.U8} {p : Nat} {f : Form} {c : Callee}
    (h : (gdForm (ahead l p 4) (next l (p + 4) 15)).or (gdForm (ahead l p 3) (next l (p + 4) 15)) = some (f, c))
    (inside : p ≤ l.length) : Lea l p ∧ GdShape l p f := by
  have three (n : Nat) (few : 3 ≤ n) (e : (ahead l p n).drop ((ahead l p n).length - 3) = [0x48, 0x8d, 0x3d]) : Lea l p := by
    have le : n ≤ p := by
      by_contra far; rw [ahead, ite_eq_right far] at e; exact absurd e (by decide)
    have long : (ahead l p n).length = n := by
      have := congrArg List.length e
      simp only [ahead, le, ite_true, List.length_map, List.length_take, List.length_drop, List.length_cons, List.length_nil] at this ⊢
      omega
    rw [long] at e
    have at_ (k : Nat) (lt : k < 3) : (l[p - 3 + k]?).map (·.val) = ([0x48, 0x8d, 0x3d] : List Nat)[k]? := by
      have := (ahead_at l p n (n - 3 + k) le (by omega)).symm.trans ((List.getElem?_drop ..).symm.trans (congrArg (·[k]?) e))
      rwa [show p - n + (n - 3 + k) = p - 3 + k by omega] at this
    exact ⟨by omega, has_of (at_ 0 (by decide)), by rw [show p - 2 = p - 3 + 1 by omega]; exact has_of (at_ 1 (by decide)),
      by rw [show p - 1 = p - 3 + 2 by omega]; exact has_of (at_ 2 (by decide))⟩
  have four (e : ahead l p 4 = [0x66, 0x48, 0x8d, 0x3d]) : 4 ≤ p ∧ Has l (p - 4) 0x66 := by
    have le : 4 ≤ p := by
      by_contra far; rw [ahead, ite_eq_right far] at e; exact absurd e (by decide)
    exact ⟨le, has_of ((ahead_at l p 4 0 le (by decide)).symm.trans (congrArg (·[0]?) e))⟩
  have one (n : Nat) (few : 3 ≤ n) (g : gdForm (ahead l p n) (next l (p + 4) 15) = some (f, c)) (short : n = 4 ∨ (ahead l p n).length ≤ 3) :
      Lea l p ∧ GdShape l p f := by
    unfold gdForm at g
    simp only [Bool.and_eq_true, beq_iff_eq] at g
    split_ifs at g with a b c
    · rcases short with rfl | s
      · obtain rfl := (Prod.mk.inj (Option.some.inj g)).1
        exact ⟨three 4 few (by rw [a.1]; rfl), .inl ⟨rfl, (four a.1).1, (four a.1).2, .inl a.2⟩⟩
      · rw [a.1] at s; exact absurd s (by decide)
    · rcases short with rfl | s
      · obtain rfl := (Prod.mk.inj (Option.some.inj g)).1
        exact ⟨three 4 few (by rw [b.1]; rfl), .inl ⟨rfl, (four b.1).1, (four b.1).2, .inr b.2⟩⟩
      · rw [b.1] at s; exact absurd s (by decide)
    · obtain rfl := (Prod.mk.inj (Option.some.inj g)).1
      exact ⟨three n few c.1, .inr ⟨rfl, c.2⟩⟩
  cases g : gdForm (ahead l p 4) (next l (p + 4) 15) with
  | some x => rw [g] at h; obtain rfl := Option.some.inj h; exact one 4 (by decide) g (.inl rfl)
  | none =>
    rw [g] at h
    refine one 3 (by decide) h (.inr ?_)
    unfold ahead; split <;> simp

/-- An offset inside a section keeps its value as an index. -/
theorem offset {o : Std.U64} (h : o.val ≤ Std.Usize.max) : (UScalar.cast .Usize o).val = o.val := by
  apply UScalar.cast_val_mod_pow_of_inBounds_eq
  have := Nat.lt_succ_of_le h
  rwa [show Std.Usize.max = 2 ^ UScalarTy.Usize.numBits - 1 by simp [Std.Usize.max, Std.Usize.numBits], Nat.succ_eq_add_one,
    Nat.sub_add_cancel Nat.one_le_two_pow] at this

theorem Has.same {l : List Std.U8} {k n : Nat} (h : Has l k n) : l[k]?.getD 0#u8 = byte n := by rw [show l[k]? = _ from h]; rfl

/-- The scanner names the reference's form. -/
theorem gd_form (s : Slice Std.U8) (o : Std.U64) {f : Form} {c : Callee}
    (h : (gdForm (ahead s.val o.val 4) (next s.val (o.val + 4) 15)).or (gdForm (ahead s.val o.val 3) (next s.val (o.val + 4) 15)) = some (f, c))
    (room : o.val + 12 ≤ s.val.length) :
    (bald_reloc_scan.tlsgd_form s o false = ok (some .Small) ∧ f = gdSmall false ∧ 4 ≤ o.val) ∨
    (bald_reloc_scan.tlsgd_form s o false = ok (some .Large) ∧ f = gdLarge false ∧ 3 ≤ o.val ∧ o.val + 19 ≤ s.val.length) := by
  have top : s.val.length ≤ Std.Usize.max := s.property
  obtain ⟨⟨start, l3, l2, l1⟩, shape⟩ := gd_shape h (by omega)
  obtain ⟨off, off_eq, off_is⟩ : ∃ off : Std.Usize, UScalar.cast .Usize o = off ∧ off.val = o.val :=
    ⟨_, rfl, offset (by omega)⟩
  rw [← off_is] at h room start l3 l2 l1 shape ⊢
  obtain ⟨e, add12, add12_w, e_is⟩ := Straight.plusSize off 12#usize (by simp; omega)
  obtain ⟨a, sub3, sub3_w, a_is⟩ := Straight.minusSize off 3#usize (by simp; omega)
  obtain ⟨b, add4, add4_w, b_is⟩ := Straight.plusSize off 4#usize (by simp; omega)
  obtain ⟨d, add8, add8_w, d_is⟩ := Straight.plusSize off 8#usize (by simp; omega)
  simp only [UScalar.ofNatCore_val_eq] at a_is b_is d_is e_is
  obtain ⟨w, cut, w_is⟩ := range s a off (by omega) (by omega)
  obtain ⟨v, cut', v_is⟩ := range s b d (by omega) (by omega)
  have lea : w.val = (Array.make 3#usize [72#u8, 141#u8, 61#u8]).val := by
    rw [w_is, a_is, view _ _ _ (by omega), show off.val - (off.val - 3) = 3 by omega]
    have l2 : Has s.val (off.val - 3 + 1) 0x8d := by rwa [show off.val - 3 + 1 = off.val - 2 by omega]
    have l1 : Has s.val (off.val - 3 + 2) 0x3d := by rwa [show off.val - 3 + 2 = off.val - 1 by omega]
    change [s.val[off.val - 3 + 0]?.getD 0#u8, s.val[off.val - 3 + 1]?.getD 0#u8, s.val[off.val - 3 + 2]?.getD 0#u8] = _
    rw [Nat.add_zero, l3.same, l2.same, l1.same]; rfl
  have call : v.val.map (·.val) = (next s.val (off.val + 4) 15).take 4 := by
    rw [v_is, b_is, d_is, next, ← List.map_take, List.take_take, show off.val + 8 - (off.val + 4) = 4 by omega]; rfl
  have low : ¬ off < 3#usize := by simp [UScalar.lt_equiv]; omega
  have high : ¬ e > Slice.len s := by simp [UScalar.lt_equiv]; omega
  have known (x : List Nat) (y : Std.Array Std.U8 4#usize) (n : (next s.val (off.val + 4) 15).take 4 = x) (z : codes x = y.val) : v.val = y.val := by
    rw [← z, ← n, ← call, codes, List.map_map]
    exact ((List.map_congr_left (fun b _ => byte_val b)).trans (List.map_id _)).symm
  have eq (y : Std.Array Std.U8 4#usize) (h : v.val = y.val) :
      core.array.equality.SharedSliceArray.eq core.cmp.PartialEqU8 v y = ok true := by
    have := Stub.equal v y; rw [decide_eq_true h] at this; exact this
  have ne (y : Std.Array Std.U8 4#usize) (h : v.val ≠ y.val) :
      core.array.equality.SharedSliceArray.eq core.cmp.PartialEqU8 v y = ok false := by
    have := Stub.equal v y; rw [decide_eq_false h] at this; exact this
  rcases shape with ⟨rfl, four, l4, small⟩ | ⟨rfl, large⟩
  · left
    obtain ⟨g, sub4, sub4_w, g_is⟩ := Straight.minusSize off 4#usize (by simp; omega)
    simp only [UScalar.ofNatCore_val_eq] at g_is
    have ge : off ≥ 4#usize := by simp [UScalar.le_equiv]; omega
    have pre : byte 0x66 = 102#u8 := rfl
    refine ⟨?_, rfl, four⟩
    rcases small with call1 | call2
    · have hit := known _ (Array.make 4#usize [102#u8, 102#u8, 72#u8, 232#u8]) call1 rfl
      simp only [bald_reloc_scan.tlsgd_form, off_eq, low, high, add12, add12_w, sub3, sub3_w, cut, Stub.differ, lea, add4, add4_w, add8, add8_w, cut', eq _ hit, ge, sub4, sub4_w,
        l4.read g g_is, pre, core.bool.Bool.then_some, lift, bind_ok, bind_tc_ok, ne_eq, not_true_eq_false, decide_true, decide_false,
        Bool.false_eq_true, ite_true, ite_false]
    · have hit := known _ (Array.make 4#usize [102#u8, 72#u8, 255#u8, 21#u8]) call2 rfl
      have miss := ne (Array.make 4#usize [102#u8, 102#u8, 72#u8, 232#u8]) (by rw [hit]; decide)
      simp only [bald_reloc_scan.tlsgd_form, off_eq, low, high, add12, add12_w, sub3, sub3_w, cut, Stub.differ, lea, add4, add4_w, add8, add8_w, cut', miss, eq _ hit, ge, sub4, sub4_w,
        l4.read g g_is, pre, core.bool.Bool.then_some, lift, bind_ok, bind_tc_ok, ne_eq, not_true_eq_false, decide_true, decide_false,
        Bool.false_eq_true, ite_true, ite_false]
  · right
    obtain ⟨run, long⟩ := large_model s off large
    obtain ⟨_, _, _, _, b0, _⟩ := large_call large
    have first_ : v.val[0]? = some (byte 0x48) := by
      rw [v_is, List.getElem?_take_of_lt (by omega), List.getElem?_drop, b_is]; exact b0
    have miss (y : Std.Array Std.U8 4#usize) (h : y.val[0]? ≠ some (byte 0x48)) := ne y (fun e => h (e ▸ first_))
    refine ⟨?_, rfl, start, long⟩
    simp only [bald_reloc_scan.tlsgd_form, off_eq, low, high, add12, add12_w, sub3, sub3_w, cut, Stub.differ, lea, add4, add4_w, add8, add8_w, cut',
      miss (Array.make 4#usize [102#u8, 102#u8, 72#u8, 232#u8]) (by decide), miss (Array.make 4#usize [102#u8, 72#u8, 255#u8, 21#u8]) (by decide),
      run, core.bool.Bool.then_some, lift, bind_ok, bind_tc_ok, ne_eq, not_true_eq_false, decide_true, decide_false,
      Bool.false_eq_true, ite_true, ite_false]

theorem widened (b : BitVec 64) (a : (b.signExtend 32).toNat = b.toNat) (c : (b.signExtend 64).toNat = b.toNat) :
    (b.signExtend System.Platform.numBits).toNat = b.toNat := by
  rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> assumption

/-- What every rewritten access needs to know: where it is, and its offset
from the thread pointer. -/
structure Local (s : Slice Std.U8) (i : ApplyInput (σ := σ)) (x : Int) : Prop where
  static : i.layout.shared = false
  bound : tls.imported i = ok false
  wide : i.obj.elf32 = false
  value : ∃ v, tls.local_offset i = ok v ∧ Is v x
  fits : Small 32 (SystemLink.reduce .signed x)

/-- TLSGD and the call after it become local-exec code. -/
theorem general_dynamic (I : Bool) (s : Slice Std.U8) (i : ApplyInput (σ := σ)) {x : Int} (h : Local s i x) {f : Form} {c : Callee}
    (exec : tls.shared_initial_exec i = ok false)
    (form : (gdForm (ahead i.src.val i.rela.r_offset.val 4) (next i.src.val (i.rela.r_offset.val + 4) 15)).or
      (gdForm (ahead i.src.val i.rela.r_offset.val 3) (next i.src.val (i.rela.r_offset.val + 4) 15)) = some (f, c))
    (inside : i.rela.r_offset.val + 12 ≤ i.src.val.length) (room : i.off.val + f.code.length ≤ s.val.length + f.back)
    (start : f.back ≤ i.off.val) :
    ∃ t, tls.apply I s i .GeneralDynamic = ok (.Ok true, t) ∧ t.val = replaced s.val f i.off.val x := by
  obtain ⟨v, value, is⟩ := h.value
  have fits := h.fits
  rw [← is.val] at fits
  rcases gd_form i.src i.rela.r_offset form inside with ⟨run, rfl, _⟩ | ⟨run, rfl, _⟩
  · change i.off.val + 16 ≤ s.val.length + 4 at room
    obtain ⟨t, e, u, write, add, add_w, put, u_is⟩ := gd_small s i.off false start (by omega) (IScalar.hcast .U32 v) is.word32
    refine ⟨u, ?_, u_is⟩
    have eight : IScalar.hcast .Usize 8#i64 = 8#usize := by
      refine (UScalar.eq_equiv _ _).mpr (Eq.trans ?_ (UScalar.ofNatCore_val_eq _).symm)
      exact widened 8#64 (by decide) (by decide)
    have sum : ∃ n, 8#i64 + 4#i64 = ok n ∧ Std.I64.wrapping_add 8#i64 4#i64 = n := ⟨_, rfl, rfl⟩
    obtain ⟨n, sum, sum_w⟩ := sum
    simp only [tls.apply, tls.apply_general_dynamic, h.static, h.bound, h.wide, exec, run, write, sum, sum_w, tls.relaxed_offset, value, check_i32, fits,
      core.result.Result.is_err, core.result.Result.Insts.CoreOpsTry.branch, eight, add, add_w, put, lift, bind_ok, bind_tc_ok, uncurry,
      Bool.false_eq_true, ite_true, ite_false]
  · change i.off.val + 22 ≤ s.val.length + 3 at room
    obtain ⟨t, e, u, write, add, add_w, put, u_is⟩ := gd_large s i.off false start (by omega) (IScalar.hcast .U32 v) is.word32
    refine ⟨u, ?_, u_is⟩
    have nine : IScalar.hcast .Usize 9#i64 = 9#usize := by
      refine (UScalar.eq_equiv _ _).mpr (Eq.trans ?_ (UScalar.ofNatCore_val_eq _).symm)
      exact widened 9#64 (by decide) (by decide)
    have sum : ∃ n, 9#i64 + 4#i64 = ok n ∧ Std.I64.wrapping_add 9#i64 4#i64 = n := ⟨_, rfl, rfl⟩
    obtain ⟨n, sum, sum_w⟩ := sum
    simp only [tls.apply, tls.apply_general_dynamic, h.static, h.bound, h.wide, exec, run, write, sum, sum_w, tls.relaxed_offset, value, check_i32, fits,
      core.result.Result.is_err, core.result.Result.Insts.CoreOpsTry.branch, nine, add, add_w, put, lift, bind_ok, bind_tc_ok, uncurry,
      Bool.false_eq_true, ite_true, ite_false]

#print axioms gd_small
#print axioms gd_large
#print axioms gd_form
#print axioms general_dynamic

end Apply
