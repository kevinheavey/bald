import MachoStubTable

/-! Selector stubs. Each field holds what the reference linker's relocation
of that kind would store there, at any offset of any output buffer. -/
open Aeneas Aeneas.Std Result bald_macho_link_image bald_macho_link_image.bald_macho_stubs
open LeFields (word)
open MachoLink.Reloc (Form)
open MachoLink.Tables (le)
open MachoBytes (raw splice)
open MachoStubReach (Outside adrpTo ldrTo near distance)
namespace MachoSelectorStub
-- Each rewrite below is used in only one of the two overflow modes.
set_option linter.unusedSimpArgs false

/-- The word is what the relocation stores, wherever it can store anything. -/
def Agrees (f : Form) (base : Nat) (at_ target : Int) (w : Nat) : Prop :=
  ∀ v, f.write base at_ target = .ok v → v = w

private theorem page_near {base : Nat} {pc target : Std.U64} {v : Nat} (low : pc.val < 2 ^ 63)
    (low' : target.val < 2 ^ 63) (is : Form.page.write base pc.val target.val = .ok v) : near pc target := by
  obtain ⟨_,rest⟩ := MachoLink.Reloc.require_then is
  obtain ⟨fit,_⟩ := MachoLink.Reloc.require_then rest
  rw [MachoStubTable.near_iff _ _ low low']
  simpa [MachoLink.Reloc.fits] using fit

private theorem page_agrees {l : List Std.U8} {k reg : Nat} {pc target : Std.U64} (small : reg < 32)
    (low : pc.val < 2 ^ 63) (low' : target.val < 2 ^ 63) (is : adrpTo (word l k) reg pc target) :
    Agrees .page (0x90000000 + reg) pc.val target.val (word l k) := by
  intro v h
  rw [MachoStubTable.page_word small low low' (page_near low low' h) is] at h
  exact (Except.ok.inj h).symm

/-- The arm64 stub of 32 bytes. It pads with breakpoints. -/
theorem selector_arm64 (out : Slice Std.U8) (field : Std.Usize) (at_ selector slot : Std.U64)
    (room : field.val + 32 ≤ out.val.length) (aligned : selector.val % 8 = 0) (aligned' : slot.val % 8 = 0)
    (low : at_.val < 2 ^ 63 - 8) (low' : selector.val < 2 ^ 63) (low'' : slot.val < 2 ^ 63) :
    ∃ after a b c d, write_objc_stub out field at_ selector slot = ok after ∧
      raw after.val = splice (raw out.val) field.val ([a,b,c,d,0xd61f0200,0xd4200020,0xd4200020,0xd4200020].flatMap (le 4)) ∧
      Agrees .page 0x90000001 at_.val selector.val a ∧ Form.low.write 0xf9400021 (at_.val + 4) selector.val = .ok b ∧
      Agrees .page 0x90000010 (at_.val + 8) slot.val c ∧ Form.low.write 0xf9400210 (at_.val + 12) slot.val = .ok d := by
  obtain ⟨after,next,run,is,w0,w1,w2,w3,w4,w5,w6,w7,rest⟩ := MachoStubReach.objc out field at_ selector slot room aligned aligned'
  have is : next.val = at_.val + 8 := by omega
  have p0 := page_agrees (reg := 1) (by decide) (by omega) low' w0
  have p1 : Form.low.write 0xf9400021 (at_.val + 4) selector.val = .ok _ :=
    MachoStubTable.load_word (base := 0xf9400021#32) (by decide) (by decide) aligned w1
  have p2 := page_agrees (reg := 16) (by decide) (by omega) low'' w2
  have p3 : Form.low.write 0xf9400210 (at_.val + 12) slot.val = .ok _ :=
    MachoStubTable.load_word (base := 0xf9400210#32) (by decide) (by decide) aligned' w3
  rw [is] at p2
  push_cast at p2
  refine ⟨after,_,_,_,_,run,?_,p0,p1,p2,p3⟩
  have all := MachoBytes.words [word after.val field.val,word after.val (field.val + 4),word after.val (field.val + 8),
      word after.val (field.val + 12),0xd61f0200,0xd4200020,0xd4200020,0xd4200020] room rest.1 rest.2 (by
    intro j h
    have : j < 8 := h
    interval_cases j
    · rfl
    · rfl
    · rfl
    · rfl
    · exact w4
    · exact w5
    · exact w6
    · exact w7)
  exact all

/-! The other stubs, as a chain of writes that each start where the last
one ended. -/

private theorem put32 (out : Slice Std.U8) (k : Std.Usize) (v : Std.U32) (room : k.val + 4 ≤ out.val.length) :
    ∃ r, bald_binary_read.endian.ByteOrder.put_at.default
        (bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
        U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) out k v = ok r ∧
      raw r.val = splice (raw out.val) k.val (le 4 v.val) ∧ r.val.length = out.val.length := by
  have four := LeFields.bytes_length v
  obtain ⟨n,a,back,r,add,wadd,cut,copy,put,is,len⟩ := MachoBytes.store out (LeFields.bytes v) k 4#usize four.symm (by omega)
  rw [MachoBytes.raw_le] at is
  refine ⟨r,?_,is,len⟩
  rw [← put]
  simp only [bald_binary_read.endian.ByteOrder.put_at.default,
    U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.SIZE,core.ops.index.IndexMutSlice,add,wadd,lift,bind_ok,cut,uncurry,
    U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.to_bytes,
    bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN,Bool.false_eq_true,ite_false,
    Array.Insts.CoreConvertAsRefSlice.as_ref]
  exact Straight.pass copy _

private theorem put16 (out : Slice Std.U8) (k : Std.Usize) (v : Std.U16) (room : k.val + 2 ≤ out.val.length) :
    ∃ r, bald_binary_read.endian.ByteOrder.put_at.default
        (bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
        U16.Insts.Bald_binary_readEndianIntArrayU82TryFromSliceError
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) out k v = ok r ∧
      raw r.val = splice (raw out.val) k.val (le 2 v.val) ∧ r.val.length = out.val.length := by
  have two : (Array.to_slice (core.num.U16.to_le_bytes v)).val.length = 2 := by simp [Array.to_slice]
  obtain ⟨n,a,back,r,add,wadd,cut,copy,put,is,len⟩ :=
    MachoBytes.store out (Array.to_slice (core.num.U16.to_le_bytes v)) k 2#usize two.symm (by omega)
  have value : raw (Array.to_slice (core.num.U16.to_le_bytes v)).val = le 2 v.val := by
    rw [← MachoBytes.raw_le16]; simp [Array.to_slice]
  rw [value] at is
  refine ⟨r,?_,is,len⟩
  rw [← put]
  simp only [bald_binary_read.endian.ByteOrder.put_at.default,
    U16.Insts.Bald_binary_readEndianIntArrayU82TryFromSliceError.SIZE,core.ops.index.IndexMutSlice,add,wadd,lift,bind_ok,cut,uncurry,
    U16.Insts.Bald_binary_readEndianIntArrayU82TryFromSliceError.to_bytes,
    bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN,Bool.false_eq_true,ite_false,
    Array.Insts.CoreConvertAsRefSlice.as_ref]
  exact Straight.pass copy _

private theorem next {o : List UInt8} {out after : List Std.U8} {k n : Nat} {a b : List UInt8}
    (is : raw after = splice (raw out) n b) (was : raw out = splice o k a) (room : k ≤ o.length) (at_ : n = k + a.length) :
    raw after = splice o k (a ++ b) := by
  rw [is,was]; exact MachoBytes.splice_next room at_

/-- The distance that a stub stores counts from a point `bias` bytes past its start. -/
private theorem distance32 (stub target bias : Std.U64) :
    ∃ pc d, Pc.at stub bias = ok pc ∧ Pc.displacement pc target = ok d ∧
      (IScalar.hcast .U32 d).val = (BitVec.ofInt 32 ((target.val : Int) - (stub.val + bias.val))).toNat := by
  obtain ⟨pc,d,a,b,bits,_⟩ := MachoStubReach.displaced stub target bias
  refine ⟨pc,d,a,b,?_⟩
  change (d.bv.signExtend 32).toNat = _
  rw [BitVec.signExtend_eq_setWidth_of_le _ (by decide),BitVec.toNat_setWidth,bits,BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofInt]
  have a : target.bv.toNat < 2 ^ 64 := target.bv.isLt
  have b : stub.bv.toNat < 2 ^ 64 := stub.bv.isLt
  have c : bias.bv.toNat < 2 ^ 64 := bias.bv.isLt
  change (2 ^ 64 - (stub.bv.toNat + bias.bv.toNat) % 2 ^ 64 + target.bv.toNat) % 2 ^ 64 % 2 ^ 32 =
    (((target.bv.toNat : Int) - (stub.bv.toNat + bias.bv.toNat)) % (2 ^ 32 : Nat)).toNat
  omega

/-- The x86-64 stub: `movq selector(%rip), %rsi` and `jmpq *slot(%rip)`. -/
theorem selector_x86_64 (out : Slice Std.U8) (field : Std.Usize) (at_ selector slot : Std.U64)
    (room : field.val + 13 ≤ out.val.length) :
    ∃ after a b, write_objc_stub_x86_64 out field at_ selector slot = ok after ∧
      raw after.val = splice (raw out.val) field.val ([0x48,0x8b,0x35] ++ (le 4 a ++ ([0xff,0x25] ++ le 4 b))) ∧
      Agrees (.relative 4) 0 (at_.val + 3) selector.val a ∧ Agrees (.relative 4) 0 (at_.val + 9) slot.val b := by
  have top : out.val.length ≤ Std.Usize.max := out.property
  have step : ∀ k : Std.Usize, k.val ≤ 13 → ∃ n, field + k = ok n ∧ Std.Usize.wrapping_add field k = n ∧
      n.val = field.val + k.val := fun k small => Straight.plusSize field k (by omega)
  obtain ⟨n1,a1,w1,is1⟩ := step 1#usize (by decide)
  obtain ⟨n3,a3,w3,is3⟩ := step 3#usize (by decide)
  obtain ⟨n7,a7,w7,is7⟩ := step 7#usize (by decide)
  obtain ⟨n9,a9,w9,is9⟩ := step 9#usize (by decide)
  replace is1 : n1.val = field.val + 1 := is1
  replace is3 : n3.val = field.val + 3 := is3
  replace is7 : n7.val = field.val + 7 := is7
  replace is9 : n9.val = field.val + 9 := is9
  obtain ⟨pc,d,q0,q1,v0⟩ := distance32 at_ selector 7#u64
  obtain ⟨pc',d',q2,q3,v1⟩ := distance32 at_ slot 13#u64
  obtain ⟨o0,p0,e0⟩ := Straight.result (Slice.update_spec out field 72#u8 (by change field.val < out.val.length; omega))
  have r0 : raw o0.val = splice (raw out.val) field.val [0x48] := by
    rw [e0,Slice.set_val_eq]; exact MachoBytes.raw_put _ _ _ (by omega)
  have l0 : o0.val.length = out.val.length := by rw [e0]; simp
  obtain ⟨o1,p1,r1,l1⟩ := put16 o0 n1 13707#u16 (by omega)
  obtain ⟨o2,p2,r2,l2⟩ := put32 o1 n3 (IScalar.hcast .U32 d) (by omega)
  obtain ⟨o3,p3,r3,l3⟩ := put16 o2 n7 9727#u16 (by omega)
  obtain ⟨o4,p4,r4,l4⟩ := put32 o3 n9 (IScalar.hcast .U32 d') (by omega)
  have fits : field.val ≤ (raw out.val).length := by simp; omega
  have r1 := next r1 r0 fits (by simp [is1])
  have r2 := next r2 r1 fits (by simp [is3])
  have r3 := next r3 r2 fits (by simp [is7])
  have r4 := next r4 r3 fits (by simp [is9])
  refine ⟨o4,(IScalar.hcast .U32 d).val,(IScalar.hcast .U32 d').val,?_,?_,?_,?_⟩
  rotate_left
  · have first : le 2 (13707#u16).val = [0x8b,0x35] := by decide
    have second : le 2 (9727#u16).val = [0xff,0x25] := by decide
    rw [r4,first,second]
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  · intro v h
    rw [MachoWords.relative_only h,v0]
    congr 3
  · intro v h
    rw [MachoWords.relative_only h,v1]
    congr 3
  · straight [write_objc_stub_x86_64,p0,a1,w1,p1,a3,w3,q0,q1,p2,a7,w7,p3,a9,w9,q2,q3,p4]

/-- The ARM stub. Two instructions each add pc, which is 12 and 24 bytes past
the stub's start, to the word stored for them. -/
theorem selector_arm (out : Slice Std.U8) (field : Std.Usize) (at_ selector slot : Std.U64)
    (room : field.val + 32 ≤ out.val.length) :
    ∃ after a b, write_objc_stub_arm out field at_ selector slot = ok after ∧
      raw after.val = splice (raw out.val) field.val
        ([0xe59f1010,0xe08f1001,0xe5911000,0xe59fc008,0xe08fc00c,0xe59cf000,a,b].flatMap (le 4)) ∧
      (at_.val + 12 + a) % 2 ^ 32 = selector.val % 2 ^ 32 ∧ (at_.val + 24 + b) % 2 ^ 32 = slot.val % 2 ^ 32 := by
  have top : out.val.length ≤ Std.Usize.max := out.property
  have step : ∀ k : Std.Usize, k.val ≤ 28 → ∃ n, field + k = ok n ∧ Std.Usize.wrapping_add field k = n ∧
      n.val = field.val + k.val := fun k small => Straight.plusSize field k (by omega)
  obtain ⟨n1,a1,w1,is1⟩ := step 4#usize (by decide)
  obtain ⟨n2,a2,w2,is2⟩ := step 8#usize (by decide)
  obtain ⟨n3,a3,w3,is3⟩ := step 12#usize (by decide)
  obtain ⟨n4,a4,w4,is4⟩ := step 16#usize (by decide)
  obtain ⟨n5,a5,w5,is5⟩ := step 20#usize (by decide)
  obtain ⟨n6,a6,w6,is6⟩ := step 24#usize (by decide)
  obtain ⟨n7,a7,w7,is7⟩ := step 28#usize (by decide)
  replace is1 : n1.val = field.val + 4 := is1
  replace is2 : n2.val = field.val + 8 := is2
  replace is3 : n3.val = field.val + 12 := is3
  replace is4 : n4.val = field.val + 16 := is4
  replace is5 : n5.val = field.val + 20 := is5
  replace is6 : n6.val = field.val + 24 := is6
  replace is7 : n7.val = field.val + 28 := is7
  obtain ⟨pc,d,q0,q1,v0⟩ := distance32 at_ selector 12#u64
  obtain ⟨pc',d',q2,q3,v1⟩ := distance32 at_ slot 24#u64
  obtain ⟨o0,p0,r0,l0⟩ := put32 out field 3852406800#u32 (by omega)
  obtain ⟨o1,p1,r1,l1⟩ := put32 o0 n1 3767472129#u32 (by omega)
  obtain ⟨o2,p2,r2,l2⟩ := put32 o1 n2 3851489280#u32 (by omega)
  obtain ⟨o3,p3,r3,l3⟩ := put32 o2 n3 3852451848#u32 (by omega)
  obtain ⟨o4,p4,r4,l4⟩ := put32 o3 n4 3767517196#u32 (by omega)
  obtain ⟨o5,p5,r5,l5⟩ := put32 o4 n5 3852267520#u32 (by omega)
  obtain ⟨o6,p6,r6,l6⟩ := put32 o5 n6 (IScalar.hcast .U32 d) (by omega)
  obtain ⟨o7,p7,r7,l7⟩ := put32 o6 n7 (IScalar.hcast .U32 d') (by omega)
  have fits : field.val ≤ (raw out.val).length := by simp; omega
  have r1 := next r1 r0 fits (by simp [is1])
  have r2 := next r2 r1 fits (by simp [is2])
  have r3 := next r3 r2 fits (by simp [is3])
  have r4 := next r4 r3 fits (by simp [is4])
  have r5 := next r5 r4 fits (by simp [is5])
  have r6 := next r6 r5 fits (by simp [is6])
  have r7 := next r7 r6 fits (by simp [is7])
  refine ⟨o7,(IScalar.hcast .U32 d).val,(IScalar.hcast .U32 d').val,?_,?_,?_,?_⟩
  rotate_left
  · have c0 : (3852406800#u32).val = 0xe59f1010 := rfl
    have c1 : (3767472129#u32).val = 0xe08f1001 := rfl
    have c2 : (3851489280#u32).val = 0xe5911000 := rfl
    have c3 : (3852451848#u32).val = 0xe59fc008 := rfl
    have c4 : (3767517196#u32).val = 0xe08fc00c := rfl
    have c5 : (3852267520#u32).val = 0xe59cf000 := rfl
    rw [r7,c0,c1,c2,c3,c4,c5]
    simp only [List.append_assoc,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  · rw [v0,BitVec.toNat_ofInt]
    change (at_.val + 12 + (((selector.val : Int) - (at_.val + (12 : Nat))) % (2 ^ 32 : Nat)).toNat) % 2 ^ 32 = _
    omega
  · rw [v1,BitVec.toNat_ofInt]
    change (at_.val + 24 + (((slot.val : Int) - (at_.val + (24 : Nat))) % (2 ^ 32 : Nat)).toNat) % 2 ^ 32 = _
    omega
  · straight [write_objc_stub_arm,p0,a1,w1,p1,a2,w2,p2,a3,w3,p3,a4,w4,p4,a5,w5,p5,a6,w6,q0,q1,p6,a7,w7,q2,q3,p7]

private theorem branch_window (x a b : Std.I64) (low : a.val = -134217728) (high : b.val = 134217728) :
    core.ops.range.Range.contains core.cmp.PartialOrdI64 core.cmp.PartialOrdI64 core.cmp.PartialOrdI64
      {start := a, «end» := b} x = ok (decide (-134217728 ≤ x.val ∧ x.val < 134217728)) := by
  by_cases l : -134217728 ≤ x.val <;>
    simp [core.ops.range.Range.contains,core.cmp.impls.PartialOrdI64.le,core.cmp.impls.PartialOrdI64.lt,
      IScalar.le_equiv,IScalar.lt_equiv,low,high,l]

/-- The words that the reference would store for the compact arm64 stub. -/
def compact (at_ selector dispatcher : Int) : CoreLink.Result (List Nat) := do
  let a ← Form.page.write 0x90000001 at_ selector
  let b ← Form.low.write 0xf9400021 (at_ + 4) selector
  let c ← Form.branch.write 0x14000000 (at_ + 8) dispatcher
  return [a,b,c]

private theorem compact_ok {at_ selector dispatcher : Int} {a b c : Nat} (first : Form.page.write 0x90000001 at_ selector = .ok a)
    (second : Form.low.write 0xf9400021 (at_ + 4) selector = .ok b)
    (third : Form.branch.write 0x14000000 (at_ + 8) dispatcher = .ok c) :
    compact at_ selector dispatcher = .ok [a,b,c] := by
  unfold compact; rw [first,second,third]; rfl

private theorem compact_only {at_ selector dispatcher : Int} {words : List Nat} (h : compact at_ selector dispatcher = .ok words) :
    ∃ a c, Form.page.write 0x90000001 at_ selector = .ok a ∧ Form.branch.write 0x14000000 (at_ + 8) dispatcher = .ok c := by
  unfold compact at h
  generalize Form.page.write 0x90000001 at_ selector = x at *
  generalize Form.low.write 0xf9400021 (at_ + 4) selector = y at *
  generalize Form.branch.write 0x14000000 (at_ + 8) dispatcher = z at *
  cases x with
  | error => cases h
  | ok a =>
    cases y with
    | error => cases h
    | ok b =>
      cases z with
      | error => cases h
      | ok c => exact ⟨a,c,rfl,rfl⟩

/-- What the Rust does with the words of the reference. -/
def Matches (out after : Slice Std.U8) (field : Nat) (r : core.result.Result Unit OutOfReach) : CoreLink.Result (List Nat) → Prop
  | .ok words => r = .Ok () ∧ raw after.val = splice (raw out.val) field (words.flatMap (le 4))
  | .error _ => r ≠ .Ok () ∧ after = out

private theorem refused {out : Slice Std.U8} {field : Nat} {e : OutOfReach} {w : CoreLink.Result (List Nat)}
    (h : ∀ words, w ≠ .ok words) : Matches out out field (.Err e) w := by
  cases w with
  | error => exact ⟨by simp,rfl⟩
  | ok words => exact absurd rfl (h words)

/-- The arm64 stub of 12 bytes. It is refused, and nothing is written, exactly
when one of its three relocations would be. -/
theorem selector_small (out : Slice Std.U8) (field : Std.Usize) (at_ selector dispatcher : Std.U64)
    (room : field.val + 12 ≤ out.val.length) (aligned : selector.val % 8 = 0)
    (low : at_.val < 2 ^ 63 - 8) (low' : selector.val < 2 ^ 63) (low'' : dispatcher.val < 2 ^ 63) :
    ∃ r after, encode_objc_stub_small out field at_ selector dispatcher = ok (r,after) ∧
      Matches out after field.val r (compact at_.val selector.val dispatcher.val) := by
  have top : out.val.length ≤ Std.Usize.max := out.property
  obtain ⟨n4,a4,w4,is4⟩ := Straight.plusSize field 4#usize (by change field.val + 4 ≤ _; omega)
  obtain ⟨n8,a8,w8,is8⟩ := Straight.plusSize field 8#usize (by change field.val + 8 ≤ _; omega)
  replace is4 : n4.val = field.val + 4 := is4
  replace is8 : n8.val = field.val + 8 := is8
  have start := MachoStubReach.start at_
  have pages := MachoStubReach.pages_run at_ selector
  by_cases close : near at_ selector
  case neg =>
    refine ⟨.Err .Selector,out,?_,refused fun words h => ?_⟩
    · straight [encode_objc_stub_small,start,pages]
      simp (disch := decide) only [MachoStubReach.window,close,decide_false,Bool.false_eq_true,ite_false,bind_ok]
    · obtain ⟨a,_,p,_⟩ := compact_only h
      exact close (page_near (by omega) low' p)
  obtain ⟨pc,d,q0,q1,bits,wraps⟩ := MachoStubReach.displaced at_ dispatcher 8#u64
  replace wraps : ((at_.val : Int) + 8 + d.val) % 2 ^ 64 = dispatcher.val := wraps
  have lo : -2 ^ 63 ≤ d.val := by scalar_tac
  have hi : d.val < 2 ^ 63 := by scalar_tac
  have away : (dispatcher.val : Int) - (at_.val + 8) = d.val := by omega
  have four : (d &&& 3#i64 != 0#i64) = decide (¬ d.val % 4 = 0) := by
    have same : d &&& 3#i64 = 0#i64 ↔ d.val % 4 = 0 := (IScalar.eq_equiv_bv_eq _ _).trans (MachoWords.fourth d.bv)
    by_cases h : d.val % 4 = 0
    · simp only [same.mpr h,h,bne_self_eq_false,not_true_eq_false,decide_false]
    · simp only [bne_iff_ne.mpr (fun e => h (same.mp e)),h,not_false_eq_true,decide_true]
  by_cases whole : d.val % 4 = 0
  case neg =>
    refine ⟨.Err .Dispatcher,out,?_,refused fun words h => ?_⟩
    · straight [encode_objc_stub_small,start,pages]
      simp (disch := decide) only [MachoStubReach.window,close,decide_true,ite_true,bind_ok,q0,q1,four,whole,not_false_eq_true]
    · obtain ⟨_,c,_,p⟩ := compact_only h
      exact whole (away ▸ (MachoWords.branch_only p).1)
  by_cases reach : -134217728 ≤ d.val ∧ d.val < 134217728
  case neg =>
    refine ⟨.Err .Dispatcher,out,?_,refused fun words h => ?_⟩
    · straight [encode_objc_stub_small,start,pages]
      simp (disch := decide) only [MachoStubReach.window,close,decide_true,ite_true,bind_ok,q0,q1,four,whole,not_true_eq_false,
        decide_false,Bool.false_eq_true,ite_false,branch_window,reach]
    · obtain ⟨_,c,_,p⟩ := compact_only h
      exact reach (away ▸ (MachoWords.branch_only p).2)
  obtain ⟨x0,b0,t0⟩ := MachoStubReach.adrp 0x90000001#u32 1 at_ selector (by decide)
  obtain ⟨x1,b1,t1⟩ := MachoStubReach.patch_ldr 0xf9400021#u32 selector ⟨((selector.bv &&& 4095#64) >>> 3).setWidth 32⟩ rfl aligned
  obtain ⟨x2,e2⟩ : ∃ x2 : Std.U32, x2 = ⟨0x14000000#32 ||| (((d.bv.sshiftRight 2).signExtend 32) &&& 0x3ffffff#32)⟩ := ⟨_,rfl⟩
  obtain ⟨o0,p0,r0,l0⟩ := put32 out field x0 (by omega)
  obtain ⟨o1,p1,r1,l1⟩ := put32 o0 n4 x1 (by omega)
  obtain ⟨o2,p2,r2,l2⟩ := put32 o1 n8 x2 (by omega)
  have fits : field.val ≤ (raw out.val).length := by simp; omega
  have r1 := next r1 r0 fits (by simp [is4])
  have r2 := next r2 r1 fits (by simp [is8])
  have w0 : Form.page.write 0x90000001 at_.val selector.val = .ok x0.val :=
    MachoStubTable.page_value (reg := 1) x0.bv.isLt (by decide) (by omega) low' close t0
  have w1 : Form.low.write 0xf9400021 (at_.val + 4) selector.val = .ok x1.val :=
    MachoStubTable.load_value (base := 0xf9400021#32) x1.bv.isLt (by decide) (by decide) aligned t1
  have w2 : Form.branch.write 0x14000000 (at_.val + 8) dispatcher.val = .ok x2.val := by
    have made := MachoWords.branch (word := x2.bv) (at_ := (at_.val : Int) + 8) (target := dispatcher.val)
      (by rw [away]; exact whole) (by rw [away]; exact reach) (by
        rw [away,e2]
        change _ ||| (BitVec.signExtend 32 _ &&& _) = _ ||| _
        rw [BitVec.signExtend_eq_setWidth_of_le _ (by decide),MachoWords.branch_field]
        rfl)
    exact made
  refine ⟨.Ok (),o2,?_,?_⟩
  · straight [encode_objc_stub_small,start,pages]
    simp (disch := decide) only [MachoStubReach.window,close,decide_true,ite_true,bind_ok,q0,q1,four,whole,not_true_eq_false,
      decide_false,Bool.false_eq_true,ite_false,branch_window,reach,true_and,b0,p0,a4,w4,Straight.shrU64,Straight.shr]
    refine (Straight.pass b1 _).trans ((Straight.pass p1 _).trans ?_)
    straight [a8,w8]
    rw [e2] at p2
    exact Straight.pass p2 _
  · rw [compact_ok w0 w1 w2]
    refine ⟨rfl,?_⟩
    rw [r2]
    simp only [List.append_assoc,List.flatMap_cons,List.flatMap_nil,List.append_nil]

#print axioms selector_arm64
#print axioms selector_small
#print axioms selector_x86_64
#print axioms selector_arm
end MachoSelectorStub
