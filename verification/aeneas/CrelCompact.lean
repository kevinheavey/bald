import CrelRows

/-! The twelve-byte form of a relocation. It keeps every field, and Bald uses
the full form for a table with a row that does not fit. -/
open Aeneas Aeneas.Std Result ParseRun LinkBytes
namespace bald_input_parse.bald_elf_crel
open bald_reloc_records (CompactRela)

theorem bits : (bald_reloc_records.KIND_BITS).val = 12 := by simp [bald_reloc_records.KIND_BITS]

theorem halved {x z : Std.U64} (h : x >>> 32#i32 = ok z ∨ lift (Std.U64.wrapping_shr x (IScalar.hcast .U32 32#i32)) = ok z) :
    z.val = x.val / 2^32 := by
  have : z = ⟨x.bv >>> 32⟩ := by
    rcases h with h | h
    · rw [Straight.shr x 32#i32 (by decide)] at h; exact (same h).symm
    · rw [Straight.shrU64 x 32#i32 (by decide)] at h; exact (same h).symm
  rw [this]
  show (x.bv >>> 32).toNat = _
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  rfl

theorem lowered32 {x z s : Std.U32} (small : s.val < 32)
    (h : x >>> s = ok z ∨ lift (Std.U32.wrapping_shr x s) = ok z) : z.val = x.val / 2^s.val := by
  have : z = ⟨x.bv >>> s.val⟩ := by
    rcases h with h | h
    · rw [Straight.shrBy x s small] at h; exact (same h).symm
    · rw [Straight.shrU32By x s small] at h; exact (same h).symm
  rw [this]
  show (x.bv >>> s.val).toNat = _
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  rfl

theorem raised32 {x z s : Std.U32} (small : s.val < 32)
    (h : x <<< s = ok z ∨ lift (Std.U32.wrapping_shl x s) = ok z) : z.val = x.val * 2^s.val % 2^32 := by
  have : z = ⟨x.bv <<< s.val⟩ := by
    rcases h with h | h
    · rw [Straight.shlBy x s small] at h; exact (same h).symm
    · rw [← same h]
      exact (UScalar.eq_equiv_bv_eq _ _).mpr (congrArg x.bv.shiftLeft (Nat.mod_eq_of_lt small))
  rw [this]
  show (x.bv <<< s.val).toNat = _
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  rfl

theorem kept {r : bald_elf_abi.Rela} {c x} (h : CompactRela.encode r = ok (some c)) (d : CompactRela.decode c = ok x) : x = r := by
  unfold CompactRela.encode at h
  peel h with kind low
  peel h with s1 high
  peel h with symbol cast
  peel h with k1 over
  rcases tested h with ⟨_,h⟩ | ⟨small,h⟩
  · cases same h
  peel h with w diff
  peel h with s2 over2
  rcases tested h with ⟨_,h⟩ | ⟨short,h⟩
  · cases same h
  peel h with r0 fits
  peel h with o0 taken
  pick h with off e
  subst e
  peel h with r1 fits1
  peel h with o1 taken1
  pick h with add e
  subst e
  peel h with up shift
  peel h with info join
  cases same h
  have kind_ : kind.val = r.r_info.val % 2^32 := by rw [← same low]; exact UScalar.cast_val_eq ..
  have symbol_ : symbol.val = r.r_info.val / 2^32 := by
    rw [← same cast,UScalar.cast_val_eq,halved (by either high)]
    exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by simpa using r.r_info.hBounds))
  have small : kind.val < 2^12 := by
    have zero : k1.val = 0 := by
      have : k1 = 0#u32 := by simpa only [bne_iff_ne,ne_eq,not_not] using small
      rw [this]; rfl
    rw [lowered32 (by rw [bits]; decide) (by either over),bits] at zero
    omega
  have short : symbol.val < 2^20 := by
    have zero : s2.val = 0 := by
      have : s2 = 0#u32 := by simpa only [bne_iff_ne,ne_eq,not_not] using short
      rw [this]; rfl
    have w_ : w.val = 20 := by rw [minus (a := 32#u32) (b := bald_reloc_records.KIND_BITS) (by rw [bits]; decide) (by either diff),bits]; rfl
    rw [lowered32 (by rw [w_]; decide) (by either over2),w_] at zero
    omega
  have info_ : info.val = symbol.val * 2^12 + kind.val := by
    have up_ := raised32 (by rw [bits]; decide) (by either shift)
    rw [bits,Nat.mod_eq_of_lt (by omega)] at up_
    rw [← same join,UScalar.val_or,up_,← Nat.shiftLeft_eq,← Nat.shiftLeft_add_eq_or_of_lt small]
  have off_ : off.val = r.r_offset.val := by
    have spec := core.convert.num.TryFromU32U64.try_from.step_spec r.r_offset
    rw [fits] at spec
    simp only [WP.spec_ok] at spec
    cases r0 with
    | Ok v =>
      cases same taken
      by_cases le : r.r_offset.val ≤ Std.U32.max
      · obtain ⟨y,eq,val⟩ := spec.1 le
        cases eq
        exact val
      · obtain ⟨_,eq⟩ := spec.2 (by omega)
    | Err _ => cases same taken
  have add_ : add.val = r.r_addend.val := by
    unfold core.convert.num.TryFromI32I64.try_from at fits1
    split at fits1
    · cases same fits1
      cases same taken1
      simp
    · cases same fits1
      cases same taken1
  unfold CompactRela.decode at d
  peel d with a0 wide
  peel d with a1 down
  peel d with a2 cast2
  peel d with a3 raise
  peel d with a4 one
  peel d with a5 less
  peel d with a6 mask
  peel d with a7 cast3
  peel d with a8 join2
  peel d with a9 cast4
  cases same d
  have d1 : a1.val = symbol.val := by
    rw [lowered32 (by rw [bits]; decide) (by either down),bits]
    show info.val / _ = _
    omega
  have d6 : a6.val = kind.val := by
    have a4_ : a4.val = 2^12 := by rw [raised32 (x := 1#u32) (s := bald_reloc_records.KIND_BITS) (by rw [bits]; decide) (by either one),bits]; rfl
    have a5_ : a5.val = 2^12 - 1 := by rw [minus (a := a4) (b := 1#u32) (by rw [a4_]; decide) (by either less),a4_]; rfl
    rw [← same mask,UScalar.val_and,a5_,Nat.and_two_pow_sub_one_eq_mod]
    show info.val % _ = _
    omega
  have d3 : a3.val = symbol.val * 2^32 := by
    have : a2.val = symbol.val := by rw [← d1,← same cast2]; exact core.convert.num.FromU64U32.from_val_eq _
    rw [doubled (by either raise),this]
    exact Nat.mod_eq_of_lt (by omega)
  have info2 : a8 = r.r_info := by
    apply UScalar.eq_of_val_eq
    have : a7.val = kind.val := by rw [← d6,← same cast3]; exact core.convert.num.FromU64U32.from_val_eq _
    rw [← same join2,UScalar.val_or,d3,this,← Nat.shiftLeft_eq,← Nat.shiftLeft_add_eq_or_of_lt (by omega),
      Nat.shiftLeft_eq]
    omega
  have off2 : a0 = r.r_offset := by
    apply UScalar.eq_of_val_eq
    rw [← off_,← same wide]; exact core.convert.num.FromU64U32.from_val_eq _
  have add2 : a9 = r.r_addend := by
    apply IScalar.eq_of_val_eq
    rw [← add_,← same cast4]; exact core.convert.num.FromI64I32.from_val_eq _
  rw [off2,info2,add2]

set_option linter.unusedSimpArgs false in
/-- Every compact row has a full form. -/
theorem expands (c : CompactRela) : ∃ x, CompactRela.decode c = ok x := by
  unfold CompactRela.decode
  have k : (bald_reloc_records.KIND_BITS).val < 32 := by rw [bits]; decide
  obtain ⟨w,sub,sub',_⟩ := Straight.minus32 ⟨(1#u32 : Std.U32).bv <<< (bald_reloc_records.KIND_BITS).val⟩ 1#u32 (by
    simp [bald_reloc_records.KIND_BITS]; decide)
  have wrap : Std.U32.wrapping_shl 1#u32 bald_reloc_records.KIND_BITS =
      ⟨(1#u32 : Std.U32).bv <<< (bald_reloc_records.KIND_BITS).val⟩ :=
    (UScalar.eq_equiv_bv_eq _ _).mpr (congrArg (1#u32 : Std.U32).bv.shiftLeft (Nat.mod_eq_of_lt k))
  have one : (1#u32 : Std.U32) <<< bald_reloc_records.KIND_BITS =
      ok ⟨(1#u32 : Std.U32).bv <<< (bald_reloc_records.KIND_BITS).val⟩ := Straight.shlBy _ _ k
  have down : c.info >>> bald_reloc_records.KIND_BITS = ok ⟨c.info.bv >>> (bald_reloc_records.KIND_BITS).val⟩ :=
    Straight.shrBy _ _ k
  have up (x : Std.U64) : x <<< 32#i32 = ok ⟨x.bv <<< 32⟩ := Straight.shl x 32#i32 (by decide)
  simp only [lift,one,wrap,down,up,sub,sub',Std.bind_ok]
  exact ⟨_,rfl⟩

open core.mem.maybe_uninit in
/-- If every row fits the short form, the reference decodes the table to the rows that Bald stores. -/
theorem compact_ok {b : Slice Std.U8} {c : CrelTable} {buffer ir out} (head : CrelTable.impl.header b = ok (.Ok c))
    (h : CrelTable.compact c buffer = ok (.Ok (.Complete ir),out)) :
    ∃ t, LinkCrel.decode (bytes b.val) = .ok t ∧ t.hasAddends = LinkCrel.explicit c.header.val ∧ Highest t.rows ir.maximum.val ∧
      List.Forall₂ (fun c r => ∃ x, CompactRela.decode c = ok x ∧ Same x r) ir.rows.val t.rows := by
  obtain ⟨own,small,head⟩ := table_ok head
  unfold CrelTable.compact at h
  peel h with r full
  obtain ⟨r,out1⟩ := r
  onward h with v
  peel h with cd top
  cases same h
  cases v with
  | none => cases same top
  | some ir' =>
    cases same top
    unfold CrelTable.fill_compact at full
    peel full with count counted
    rcases tested full with ⟨_,full⟩ | ⟨many_,full⟩
    · peel full with e _e; cases same full
    have count_ := sized (n := buffer.len) small counted (by simpa only [bne_iff_ne,ne_eq,not_not] using many_)
    unfold CrelTable.compact_rows at full
    peel full with r run
    obtain ⟨r,o⟩ := r
    have keeps : Keeps CrelTable.compact_rows.closure.Insts.CoreOpsFunctionFnMutTupleRelaResultCompactRelaMalformed
        (fun _ => True) (fun c x => CompactRela.decode c = ok x) := by
      intro c x t c' _ call
      refine ⟨trivial,?_⟩
      peel call with e encoded
      peel call with r taken
      cases same call
      cases supplied taken
      obtain ⟨y,full⟩ := expands t
      show CompactRela.decode t = ok x
      rw [full,kept encoded full]
    cases r with
    | Err e => cases e <;> (first | (peel full with x _x; cases same full) | cases same full)
    | Ok rows =>
      cases same full
      rw [own] at run
      obtain ⟨t,ref,explicit_,bound,ts,slots,made,read⟩ := records_ok keeps trivial count_ head run
      exact ⟨t,ref,explicit_,bound,by rw [all_read slots read]; exact made⟩

#print axioms compact_ok

end bald_input_parse.bald_elf_crel
