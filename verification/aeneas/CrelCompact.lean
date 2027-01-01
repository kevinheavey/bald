import CrelRows
import RelocWord

/-! The eight-byte form of a relocation. It keeps every field, and Bald uses
the full form for a table with a row that does not fit. -/
open Aeneas Aeneas.Std Result ParseRun LinkBytes
namespace bald_input_parse.bald_elf_crel
open bald_reloc_records (CompactRela)

theorem decode_compact (c : CompactRela) :
    CompactRela.decode c = ok ⟨⟨((c.bv.setWidth 32) >>> 10).setWidth 64⟩,
      ⟨c.bv &&& RelocWord.mask⟩, ⟨c.bv.sshiftRight 48⟩⟩ := by
  straight [CompactRela.decode, CompactRela.INFO, RelocWord.mask]

theorem encode_compact (r : bald_elf_abi.Rela) :
    CompactRela.encode r =
    if r.r_info &&& ~~~CompactRela.INFO ||| (⟨r.r_offset.bv >>> 22⟩ : Std.U64) |||
        (⟨(r.r_addend.bv + 32768#64) >>> 16⟩ : Std.U64) != 0#u64 then ok none
    else ok (some (r.r_info ||| (⟨r.r_offset.bv <<< 10⟩ : Std.U64) ||| (⟨r.r_addend.bv <<< 48⟩ : Std.U64))) := by
  have cast (x : Std.I64) : (IScalar.hcast .U64 x).bv = x.bv := BitVec.signExtend_eq x.bv
  straight [CompactRela.encode, cast]

theorem kept {r : bald_elf_abi.Rela} {c x} (h : CompactRela.encode r = ok (some c)) (d : CompactRela.decode c = ok x) :
    x = r := by
  rw [encode_compact] at h
  split at h
  · cases same h
  rename_i fit
  cases Option.some.inj (same h)
  rw [decode_compact] at d
  cases same d
  simp only [bne_iff_ne,ne_eq,not_not,CompactRela.INFO] at fit
  obtain ⟨off, info, add⟩ := RelocWord.recover r.r_info.bv r.r_offset.bv r.r_addend.bv
    ((UScalar.eq_equiv_bv_eq _ _).mp fit)
  cases r
  congr 1
  · exact (UScalar.eq_equiv_bv_eq _ _).mpr off
  · exact (UScalar.eq_equiv_bv_eq _ _).mpr info
  · exact (IScalar.eq_equiv_bv_eq _ _).mpr add
/-- Every compact row has a full form. -/
theorem expands (c : CompactRela) : ∃ x, CompactRela.decode c = ok x := ⟨_,decode_compact c⟩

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
