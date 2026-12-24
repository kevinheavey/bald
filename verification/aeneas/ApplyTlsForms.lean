import ApplyTls

/-! Accesses with one instruction: a load or an addition of the offset, and
the address of a descriptor. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
open LinkReference.TlsLower
set_option linter.unusedSimpArgs false

namespace Apply
variable {σ : Type} [Foreign σ] [ForeignCalls σ]

theorem held {p : Prop} [Decidable p] {u : Unit} : (guard p : Option Unit) = some u ↔ p := by
  unfold guard; split <;> simp_all [pure, failure]

/-- The bytes before a field, when all are there. -/
theorem before_field {l : List Std.U8} {p n : Nat} {bytes : List Nat} (h : ahead l p n = bytes) (long : bytes.length = n) (some_ : 0 < n) :
    n ≤ p ∧ (∀ k (lt : k < n), Has l (p - n + k) bytes[k]) ∧ ∀ b ∈ bytes, b < 256 := by
  have le : n ≤ p := by
    by_contra far; rw [ahead, ite_eq_right far] at h; rw [← h] at long; simp at long; omega
  refine ⟨le, fun k lt => has_of ?_, fun b mem => ?_⟩
  · rw [← ahead_at l p n k le lt, h]; exact List.getElem?_eq_getElem _
  · rw [← h, ahead, ite_eq_left le] at mem
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp mem
    exact u.bv.isLt

/-- A `rip`-relative operand names one of eight registers. -/
theorem rip {m r : Nat} (h : ripReg m = some r) (small : m < 256) : r < 8 ∧ m = 8 * r + 5 := by
  unfold ripReg at h
  have all : ∀ m < 256, m &&& 0xc7 = 5 → m >>> 3 < 8 ∧ m = 8 * (m >>> 3) + 5 := by decide +kernel
  split at h
  · rename_i e; obtain rfl := Option.some.inj h; exact all m small (by simpa using e)
  · simp at h

theorem ie_shape {b : List Nat} {f : Form} (h : ieForm b = some f) (small : ∀ x ∈ b, x < 256) :
    ∃ rex op r, b = [rex, op, 8 * r + 5] ∧ (rex = 0x48 ∨ rex = 0x4c) ∧ r < 8 ∧
      (op = 0x8b ∧ f = ⟨3, [0x48 + (rex >>> 2 &&& 1), 0xc7, 0xc0 + r, 0, 0, 0, 0], some 3⟩ ∨
       op = 0x03 ∧ r = 4 ∧ f = ⟨3, [0x48 + (rex >>> 2 &&& 1), 0x81, 0xc4, 0, 0, 0, 0], some 3⟩ ∨
       op = 0x03 ∧ r ≠ 4 ∧ f = ⟨3, [rex + (rex >>> 2 &&& 1), 0x8d, 0x80 + 9 * r, 0, 0, 0, 0], some 3⟩) := by
  unfold ieForm at h
  split at h
  · rename_i rex op m
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, held, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨_, rex_is, r, reg, h⟩ := h
    obtain ⟨lt, rfl⟩ := rip reg (small m (by simp))
    refine ⟨rex, op, r, rfl, rex_is, lt, ?_⟩
    split at h
    · rename_i e; exact .inl ⟨e, (Option.some.inj h).symm⟩
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, held, beq_iff_eq] at h
      obtain ⟨_, three, h⟩ := h
      split at h
      · rename_i e; exact .inr (.inl ⟨three, e, (Option.some.inj h).symm⟩)
      · rename_i e; exact .inr (.inr ⟨three, e, (Option.some.inj h).symm⟩)
  · simp at h

theorem desc_shape {b : List Nat} {f : Form} (h : descForm b = some f) (small : ∀ x ∈ b, x < 256) :
    ∃ rex r, b = [rex, 0x8d, 8 * r + 5] ∧ (rex = 0x48 ∨ rex = 0x4c) ∧ r < 8 ∧
      f = ⟨3, [0x48 + (rex >>> 2 &&& 1), 0xc7, 0xc0 + r, 0, 0, 0, 0], some 3⟩ := by
  unfold descForm at h
  split at h
  · rename_i rex m
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, held, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨_, rex_is, r, reg, h⟩ := h
    obtain ⟨lt, rfl⟩ := rip reg (small m (by simp))
    exact ⟨rex, r, rfl, rex_is, lt, (Option.some.inj h).symm⟩
  · simp at h

theorem apx_shape {op : Nat} {b : List Nat} {f : Form} (h : apxForm op b = some f) (small : ∀ x ∈ b, x < 256) :
    ∃ p r, b = [0xd5, p, op, 8 * r + 5] ∧ p &&& 0xbb = 8 ∧ p < 256 ∧ r < 8 ∧
      f = ⟨4, [0xd5, swapRex2 p, 0xc7, 0xc0 + r, 0, 0, 0, 0], some 4⟩ := by
  unfold apxForm at h
  split at h
  · rename_i p o m
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, held, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨_, ⟨rfl, map⟩, r, reg, h⟩ := h
    obtain ⟨lt, rfl⟩ := rip reg (small m (by simp))
    exact ⟨p, r, rfl, map, small p (by simp), lt, (Option.some.inj h).symm⟩
  · simp at h

/-- Three stores that end at the field. -/
theorem triple (s : Slice Std.U8) (off a b c : Std.Usize) (x y z : Std.U8) (start : 3 ≤ off.val) (room : off.val ≤ s.val.length)
    (a_is : a.val = off.val - 3) (b_is : b.val = off.val - 2) (c_is : c.val = off.val - 1) :
    ∃ t u v, Slice.update s a x = ok t ∧ Slice.update t b y = ok u ∧ Slice.update u c z = ok v ∧
      v.val = s.val.setSlice! (off.val - 3) [x, y, z] := by
  obtain ⟨t, one, t_is⟩ := update s a x (by omega)
  obtain ⟨u, two, u_is⟩ := update t b y (by rw [t_is, edited_length]; omega)
  obtain ⟨v, three, v_is⟩ := update u c z (by rw [u_is, edited_length, t_is, edited_length]; omega)
  refine ⟨t, u, v, one, two, three, ?_⟩
  rw [v_is, u_is, t_is, a_is, b_is, c_is, join _ _ _ _ _ (by simp; omega), join _ _ _ _ _ (by simp; omega)]; rfl

/-- The same three bytes, the middle one last. -/
theorem triple' (s : Slice Std.U8) (off a b c : Std.Usize) (x y z : Std.U8) (start : 3 ≤ off.val) (room : off.val ≤ s.val.length)
    (a_is : a.val = off.val - 3) (b_is : b.val = off.val - 2) (c_is : c.val = off.val - 1) :
    ∃ t u v, Slice.update s a x = ok t ∧ Slice.update t c z = ok u ∧ Slice.update u b y = ok v ∧
      v.val = s.val.setSlice! (off.val - 3) [x, y, z] := by
  obtain ⟨t, one, t_is⟩ := update s a x (by omega)
  obtain ⟨u, two, u_is⟩ := update t c z (by rw [t_is, edited_length]; omega)
  obtain ⟨v, three, v_is⟩ := update u b y (by rw [u_is, edited_length, t_is, edited_length]; omega)
  refine ⟨t, u, v, one, two, three, ?_⟩
  rw [v_is, u_is, t_is, a_is, b_is, c_is, join_before _ _ _ _ _ (by simp; omega), join _ _ _ _ _ (by simp; omega)]; rfl

/-- Three bytes and then the field make the reference's instruction. -/
theorem finish (l : List Std.U8) (off : Nat) (x y z : Nat) (v : Int) (start : 3 ≤ off) :
    (l.setSlice! (off - 3) [byte x, byte y, byte z]).setSlice! off (little 4 (CoreLink.Patch.word 4 v)) =
      replaced l ⟨3, [x, y, z, 0, 0, 0, 0], some 3⟩ off v := by
  rw [join _ _ _ _ _ (by simp; omega)]
  exact (overlay l (codes [x, y, z]) (codes [0, 0, 0, 0]) [] (little 4 (CoreLink.Patch.word 4 v)) (off - 3) (off - 3 + 3) (by simp [codes]) (by simp [codes, little_length])).symm

/-- What a rewritten first byte is, for a REX or a REX2 prefix. -/
theorem register_bytes (r : Nat) (lt : r < 8) :
    (⟨(byte (8 * r + 5)).bv >>> 3⟩ &&& 7#u8 : Std.U8) = byte r ∧ 192#u8 ||| byte r = byte (0xc0 + r) ∧
      (r = 4 → byte (0xc0 + r) = byte 0xc4) ∧ (byte (8 * r + 5) &&& 199#u8) = 5#u8 ∧
      128#u8 ||| ⟨(byte r).bv <<< 3⟩ ||| byte r = byte (0x80 + 9 * r) := by
  interval_cases r <;> decide +kernel

private theorem rexes (rex : Nat) (h : rex = 0x48 ∨ rex = 0x4c) :
    72#u8 ||| (⟨(byte rex).bv >>> 2⟩ &&& 1#u8) = byte (0x48 + (rex >>> 2 &&& 1)) ∧
      byte rex ||| (⟨(byte rex).bv >>> 2⟩ &&& 1#u8) = byte (rex + (rex >>> 2 &&& 1)) := by
  rcases h with rfl | rfl <;> decide +kernel

theorem swap (p : Nat) (small : p < 256) (map : p &&& 0xbb = 8) :
    bald_x86_got_relax.rex2_reg_to_rm (byte p) = ok (byte (swapRex2 p)) := by
  have all : ∀ p : Fin 256, p.val &&& 0xbb = 8 →
      (byte p &&& 8#u8) ||| ((⟨(byte p).bv >>> 2⟩ : Std.U8) &&& 16#u8) ||| ((⟨(byte p).bv >>> 2⟩ : Std.U8) &&& 1#u8) = byte (swapRex2 p) := by decide +kernel
  have shift : byte p >>> 2#i32 = ok ⟨(byte p).bv >>> 2⟩ := Straight.shr (byte p) 2#i32 (by decide)
  simp only [bald_x86_got_relax.rex2_reg_to_rm, shift, lift, bind_ok, bind_tc_ok, shr1, shr2, shr3, shl1, shl3]
  exact congrArg ok (all ⟨p, small⟩ map)

/-- The bytes that the scanner's rewrite stores for each kind of instruction. -/
theorem rewrite_run (s src : Slice Std.U8) (off o : Std.Usize) (kind : bald_reloc_scan.GotTpRewrite) (apx : Bool) (p r q e m : Nat)
    (lt : r < 8) (before : 3 ≤ o.val) (has_p : Has src.val (o.val - 3) p) (has_m : Has src.val (o.val - 1) (8 * r + 5))
    (start : 3 ≤ off.val) (room : off.val ≤ s.val.length)
    (shape : apx = true ∧ kind = .MovImm ∧ p < 256 ∧ p &&& 0xbb = 8 ∧ q = swapRex2 p ∧ e = 0xc7 ∧ m = 0xc0 + r ∨
      apx = false ∧ (p = 0x48 ∨ p = 0x4c) ∧
        (kind = .MovImm ∧ q = 0x48 + (p >>> 2 &&& 1) ∧ e = 0xc7 ∧ m = 0xc0 + r ∨
         kind = .AddImm ∧ q = 0x48 + (p >>> 2 &&& 1) ∧ e = 0x81 ∧ m = 0xc0 + r ∨
         kind = .LeaDisp ∧ q = p + (p >>> 2 &&& 1) ∧ e = 0x8d ∧ m = 0x80 + 9 * r)) :
    ∃ t, bald_reloc_scan.rewrite_gottpoff s off src o kind apx = ok t ∧
      t.val = s.val.setSlice! (off.val - 3) [byte q, byte e, byte m] := by
  obtain ⟨a, sub3, sub3_w, a_is⟩ := Straight.minusSize o 3#usize (by simp; omega)
  obtain ⟨c, sub1, sub1_w, c_is⟩ := Straight.minusSize o 1#usize (by simp; omega)
  obtain ⟨x, sub3', sub3'_w, x_is⟩ := Straight.minusSize off 3#usize (by simp; omega)
  obtain ⟨y, sub2', sub2'_w, y_is⟩ := Straight.minusSize off 2#usize (by simp; omega)
  obtain ⟨z, sub1', sub1'_w, z_is⟩ := Straight.minusSize off 1#usize (by simp; omega)
  simp only [UScalar.ofNatCore_val_eq] at a_is c_is x_is y_is z_is
  obtain ⟨t, u, v, one, two, three, v_is⟩ := triple s off x y z (byte q) (byte e) (byte m) start room x_is y_is z_is
  refine ⟨v, ?_, v_is⟩
  obtain ⟨reg, mov, _, _, lea⟩ := register_bytes r lt
  have base := has_p.read a a_is
  have mode := has_m.read c c_is
  have shift (b : Std.U8) := Straight.shr b 3#i32 (by decide)
  have shift2 (b : Std.U8) := Straight.shr b 2#i32 (by decide)
  have left (b : Std.U8) := Straight.shl b 3#i32 (by decide)
  have h3 : (3#i32).toNat = 3 := rfl
  have h2 : (2#i32).toNat = 2 := rfl
  rcases shape with ⟨rfl, rfl, small, map, rfl, rfl, rfl⟩ | ⟨rfl, rex, ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩⟩
  · have e : byte 0xc7 = 199#u8 := rfl
    rw [e] at two
    simp only [bald_reloc_scan.rewrite_gottpoff, sub3, sub3_w, base, sub1, sub1_w, mode, shift, h3, reg, swap p small map, sub3', sub3'_w, one, mov, sub2', sub2'_w, two, sub1', sub1'_w, three,
      lift, bind_ok, bind_tc_ok, uncurry, ite_true, shr1, shr2, shr3, shl1, shl3]
  · have e : byte 0xc7 = 199#u8 := rfl
    rw [e] at two
    simp only [bald_reloc_scan.rewrite_gottpoff, sub3, sub3_w, base, sub1, sub1_w, mode, shift, shift2, h3, h2, reg, (rexes p rex).1, sub3', sub3'_w, one, mov, sub2', sub2'_w, two, sub1', sub1'_w,
      three, lift, bind_ok, bind_tc_ok, uncurry, Bool.false_eq_true, ite_false, shr1, shr2, shr3, shl1, shl3]
  · have e : byte 0x81 = 129#u8 := rfl
    rw [e] at two
    simp only [bald_reloc_scan.rewrite_gottpoff, sub3, sub3_w, base, sub1, sub1_w, mode, shift, shift2, h3, h2, reg, (rexes p rex).1, sub3', sub3'_w, one, mov, sub2', sub2'_w, two, sub1', sub1'_w,
      three, lift, bind_ok, bind_tc_ok, uncurry, Bool.false_eq_true, ite_false, shr1, shr2, shr3, shl1, shl3]
  · have e : byte 0x8d = 141#u8 := rfl
    rw [e] at two
    simp only [bald_reloc_scan.rewrite_gottpoff, sub3, sub3_w, base, sub1, sub1_w, mode, shift, shift2, left, h3, h2, reg, (rexes p rex).2, sub3', sub3'_w, one, lea, sub2', sub2'_w, two,
      sub1', sub1'_w, three, lift, bind_ok, bind_tc_ok, uncurry, Bool.false_eq_true, ite_false, shr1, shr2, shr3, shl1, shl3]

/-- `gottpoff_relaxable` accepts what the reference rewrites. -/
theorem relaxable (src : Slice Std.U8) (at_ : Std.U64) (o : Std.Usize) (rtype : Std.U32) (is : UScalar.cast .Usize at_ = o) (p r op : Nat)
    (lt : r < 8) (before : 3 ≤ o.val) (after : o.val + 4 ≤ src.val.length)
    (has_p : Has src.val (o.val - 3) p) (has_op : Has src.val (o.val - 2) op) (has_m : Has src.val (o.val - 1) (8 * r + 5))
    (kind : bald_reloc_scan.GotTpRewrite)
    (shape : rtype = ⟨44#32⟩ ∧ kind = .MovImm ∧ op = 0x8b ∧ p < 256 ∧ p &&& 0xbb = 8 ∧ 4 ≤ o.val ∧ Has src.val (o.val - 4) 0xd5 ∨
      rtype = ⟨22#32⟩ ∧ (p = 0x48 ∨ p = 0x4c) ∧ (op = 0x8b ∧ kind = .MovImm ∨ op = 0x03 ∧ r = 4 ∧ kind = .AddImm ∨ op = 0x03 ∧ r ≠ 4 ∧ kind = .LeaDisp)) :
    bald_reloc_scan.gottpoff_relaxable rtype src at_ = ok (some kind) := by
  have top : src.val.length ≤ Std.Usize.max := src.property
  obtain ⟨e, add4, add4_w, e_is⟩ := Straight.plusSize o 4#usize (by simp; omega)
  obtain ⟨a, sub3, sub3_w, a_is⟩ := Straight.minusSize o 3#usize (by simp; omega)
  obtain ⟨b, sub2, sub2_w, b_is⟩ := Straight.minusSize o 2#usize (by simp; omega)
  obtain ⟨c, sub1, sub1_w, c_is⟩ := Straight.minusSize o 1#usize (by simp; omega)
  simp only [UScalar.ofNatCore_val_eq] at a_is b_is c_is e_is
  have low : ¬ o < 3#usize := by simp [UScalar.lt_equiv]; omega
  have high : ¬ e > Slice.len src := by simp [UScalar.lt_equiv]; omega
  obtain ⟨reg, _, _, rip_, _⟩ := register_bytes r lt
  have one := has_p.read a a_is
  have two := has_op.read b b_is
  have three := has_m.read c c_is
  have shift (b : Std.U8) := Straight.shr b 3#i32 (by decide)
  have h3 : (3#i32).toNat = 3 := rfl
  have five : (5#u8 != 5#u8) = false := by decide
  rcases shape with ⟨rfl, rfl, rfl, small, map, more, first_⟩ | ⟨rfl, rex, op_is⟩
  · obtain ⟨d, sub4, sub4_w, d_is⟩ := Straight.minusSize o 4#usize (by simp; omega)
    simp only [UScalar.ofNatCore_val_eq] at d_is
    have ge : o ≥ 4#usize := by simp [UScalar.le_equiv]; omega
    have code : (⟨44#32⟩ : Std.U32) = bald_elf_types.R_X86_64_CODE_4_GOTTPOFF := by unfold bald_elf_types.R_X86_64_CODE_4_GOTTPOFF; rfl
    have m1 : byte 0xd5 = 213#u8 := rfl
    have m2 : byte 0x8b = 139#u8 := rfl
    have m3 : byte p &&& 187#u8 = 8#u8 := masked p 187 8 map
    simp only [bald_reloc_scan.gottpoff_relaxable, is, low, add4, add4_w, high, sub1, sub1_w, three, rip_, five, sub3, sub3_w, one, sub2, sub2_w, two, code, ge, sub4, sub4_w,
      first_.read d d_is, m1, m2, m3, core.bool.Bool.then_some, lift, bind_ok, bind_tc_ok, decide_true, Bool.false_eq_true, ite_true, ite_false]
  · have code : (⟨22#32⟩ : Std.U32) ≠ bald_elf_types.R_X86_64_CODE_4_GOTTPOFF := by unfold bald_elf_types.R_X86_64_CODE_4_GOTTPOFF; decide
    have x1 : (byte 0x48 != 72#u8) = false := by decide
    have x2 : (byte 0x4c != 72#u8) = true := by decide
    have x3 : (byte 0x4c != 76#u8) = false := by decide
    have m2 : byte 0x8b = ⟨139#8⟩ := rfl
    have m3 : byte 0x03 = ⟨3#8⟩ := rfl
    have r4 : byte 4 = 4#u8 := rfl
    have rn (h : r ≠ 4) : byte r ≠ 4#u8 := by interval_cases r <;> first | exact absurd rfl h | decide
    rcases rex with rfl | rfl <;> rcases op_is with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, ne, rfl⟩ <;> (try replace ne := rn ne) <;>
      simp only [bald_reloc_scan.gottpoff_relaxable, is, low, add4, add4_w, high, sub1, sub1_w, three, rip_, five, sub3, sub3_w, one, sub2, sub2_w, two, code, x1, x2, x3, m2, m3,
        shift, h3, reg, r4, *, lift, bind_ok, bind_tc_ok, Bool.false_eq_true, ite_true, ite_false, shr1, shr2, shr3, shl1, shl3]

theorem evex_shape {b : List Nat} {f : Form} (h : evexForm b = some f) (small : ∀ x ∈ b, x < 256) :
    ∃ p0 p1 p2 op r, b = [0x62, p0, p1, p2, op, 8 * r + 5] ∧ (op = 1 ∨ op = 3) ∧ p0 &&& 0x6f = 0x64 ∧ p1 &&& 0x87 = 0x84 ∧
      p2 &&& 0xf3 = 0x10 ∧ r < 8 ∧ p0 < 256 ∧
      f = ⟨6, [0x62, 0xd4 ||| (p0 &&& 0x80) >>> 2 ||| ((p0 &&& 0x10) ^^^ 0x10) >>> 1, p1, p2, 0x81, 0xc0 + r, 0, 0, 0, 0], some 6⟩ := by
  unfold evexForm at h
  split at h
  · rename_i p0 p1 p2 op m
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, held, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨_, ⟨⟨⟨op_is, a⟩, b⟩, c⟩, r, reg, h⟩ := h
    obtain ⟨lt, rfl⟩ := rip reg (small m (by simp))
    exact ⟨p0, p1, p2, op, r, rfl, op_is, a, b, c, lt, small p0 (by simp), (Option.some.inj h).symm⟩
  · simp at h

/-- `evex_gottpoff_add` gives the first six bytes of the reference's code. -/
theorem evex_run (src : Slice Std.U8) (at_ : Std.U64) {f : Form} (h : evexForm (ahead src.val at_.val 6) = some f)
    (after : at_.val + 4 ≤ src.val.length) :
    6 ≤ at_.val ∧ ∃ (x : Std.Array Std.U8 6#usize) (tail : List Nat), bald_x86_got_relax.evex_gottpoff_add src at_ (-4)#i64 = ok (some x) ∧
      tail.length = 6 ∧ x.val = codes tail ∧ f = ⟨6, tail ++ [0, 0, 0, 0], some 6⟩ := by
  have top : src.val.length ≤ Std.Usize.max := src.property
  have small : ∀ x ∈ ahead src.val at_.val 6, x < 256 := by
    intro b mem; unfold ahead at mem; split at mem
    · obtain ⟨u, _, rfl⟩ := List.mem_map.mp mem; exact u.bv.isLt
    · simp at mem
  obtain ⟨p0, p1, p2, op, r, is, op_is, m0, m1, m2, lt, low, rfl⟩ := evex_shape h small
  obtain ⟨le, has, _⟩ := before_field is rfl (by decide)
  refine ⟨le, ?_⟩
  obtain ⟨q, conv, yes, _⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec at_)
  obtain ⟨o, rfl, o_is⟩ := yes (by omega)
  have subs := Std.Usize.checked_sub_bv_spec o 6#usize
  have adds := Std.Usize.checked_add_bv_spec o 4#usize
  cases d_eq : Std.Usize.checked_sub o 6#usize with
  | none => rw [d_eq] at subs; simp at subs; omega
  | some d =>
  cases e_eq : Std.Usize.checked_add o 4#usize with
  | none => rw [e_eq] at adds; simp at adds; omega
  | some e =>
  rw [d_eq] at subs
  rw [e_eq] at adds
  have d_is : d.val = o.val - 6 := by have := subs.2.1; simp at this; omega
  have e_is : e.val = o.val + 4 := by have := adds.2.1; simpa using this
  have fine : d ≤ e ∧ e ≤ src.length := ⟨by simp [UScalar.le_equiv]; omega, by simp only [Slice.length]; omega⟩
  obtain ⟨w, get, w_is⟩ : ∃ w : Slice Std.U8, core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) src
      {start := d, «end» := e} = ok (some w) ∧ w.val = (src.val.drop (at_.val - 6)).take 10 := by
    refine ⟨.from (src.val.slice d.val e.val) (by scalar_tac), ?_, ?_⟩
    · simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get]
      rw [ite_eq_left ⟨by scalar_tac, by simp only [Slice.length]; scalar_tac⟩]
    · simp [List.slice, d_is, e_is, o_is, show at_.val + 4 - (at_.val - 6) = 10 by omega]
  have long : Slice.len w = 10#usize := by
    apply (UScalar.eq_equiv _ _).mpr
    simp only [Slice.len_val, Slice.length, w_is, List.length_take, List.length_drop, UScalar.ofNatCore_val_eq]; omega
  have at_k (k n : Nat) (lt : k < 6) (h : Has src.val (at_.val - 6 + k) n) : Has w.val k n := by
    rw [Has, w_is, List.getElem?_take_of_lt (by omega), List.getElem?_drop]; exact h
  have r0 := (at_k 0 _ (by decide) (has 0 (by decide))).read 0#usize rfl
  have r1 := (at_k 1 _ (by decide) (has 1 (by decide))).read 1#usize rfl
  have r2 := (at_k 2 _ (by decide) (has 2 (by decide))).read 2#usize rfl
  have r3 := (at_k 3 _ (by decide) (has 3 (by decide))).read 3#usize rfl
  have r4 := (at_k 4 _ (by decide) (has 4 (by decide))).read 4#usize rfl
  have r5 := (at_k 5 _ (by decide) (has 5 (by decide))).read 5#usize rfl
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at r0 r1 r2 r3 r4 r5
  have w0 : byte 0x62 = ⟨98#8⟩ := rfl
  have t0 : (byte p0 &&& 111#u8 != 100#u8) = false := by rw [show 111#u8 = byte 0x6f from rfl, masked _ _ _ m0]; decide
  have t1 : (byte p1 &&& 135#u8 != 132#u8) = false := by rw [show 135#u8 = byte 0x87 from rfl, masked _ _ _ m1]; decide
  have t2 : (byte p2 &&& 243#u8 != 16#u8) = false := by rw [show 243#u8 = byte 0xf3 from rfl, masked _ _ _ m2]; decide
  obtain ⟨reg, mov, _, rip_, _⟩ := register_bytes r lt
  have t3 : (byte (8 * r + 5) &&& 199#u8 != 5#u8) = false := by rw [rip_]; decide
  have t4 : ((-4)#i64 != (-4)#i64) = false := by decide
  have s2 (b : Std.U8) : b >>> 2#i32 = ok ⟨b.bv >>> 2⟩ := Straight.shr b 2#i32 (by decide)
  have s1 (b : Std.U8) : b >>> 1#i32 = ok ⟨b.bv >>> 1⟩ := Straight.shr b 1#i32 (by decide)
  have s3 (b : Std.U8) : b >>> 3#i32 = ok ⟨b.bv >>> 3⟩ := Straight.shr b 3#i32 (by decide)
  have base : ∀ p : Fin 256, 212#u8 ||| (⟨(byte p &&& 128#u8).bv >>> 2⟩ : Std.U8) ||| (⟨(~~~ byte p &&& 16#u8).bv >>> 1⟩ : Std.U8) =
      byte (0xd4 ||| (p.val &&& 0x80) >>> 2 ||| ((p.val &&& 0x10) ^^^ 0x10) >>> 1) := by decide +kernel
  replace base := base ⟨p0, low⟩
  refine ⟨Array.make 6#usize [98#u8, byte (0xd4 ||| (p0 &&& 0x80) >>> 2 ||| ((p0 &&& 0x10) ^^^ 0x10) >>> 1), byte p1, byte p2, 129#u8, byte (0xc0 + r)],
    [0x62, 0xd4 ||| (p0 &&& 0x80) >>> 2 ||| ((p0 &&& 0x10) ^^^ 0x10) >>> 1, p1, p2, 0x81, 0xc0 + r], ?_, rfl, rfl, rfl⟩
  rcases op_is with rfl | rfl
  · have w4 : byte 1 = ⟨1#8⟩ := rfl
    simp only [bald_x86_got_relax.evex_gottpoff_add, conv, core.result.Result.ok, core.option.Try.branch, d_eq, e_eq, get, long, r0, r1, r2, r3, r4, r5,
      w0, w4, t0, t1, t2, t3, t4, s1, s2, s3, reg, mov, base, lift, bind_ok, bind_tc_ok, Bool.false_eq_true, ite_true, ite_false, shr1, shr2, shr3, shl1, shl3]
  · have w4 : byte 3 = ⟨3#8⟩ := rfl
    simp only [bald_x86_got_relax.evex_gottpoff_add, conv, core.result.Result.ok, core.option.Try.branch, d_eq, e_eq, get, long, r0, r1, r2, r3, r4, r5,
      w0, w4, t0, t1, t2, t3, t4, s1, s2, s3, reg, mov, base, lift, bind_ok, bind_tc_ok, Bool.false_eq_true, ite_true, ite_false, shr1, shr2, shr3, shl1, shl3]

end Apply
