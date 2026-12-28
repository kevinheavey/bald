import ApplyMerged

/-! Relocations that write nothing, and those of a weak symbol that no input defines. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
set_option linter.unusedSimpArgs false

namespace Apply
variable {σ : Type} [Foreign σ] [ForeignCalls σ] {L : Type}

/-- A record of type `R_X86_64_NONE` whose offset is in the section. LLD's mode ignores its symbol, and GNU ld's accepts it. -/
structure Quiet (S : Section (σ := σ)) (r : bald_elf_abi.Rela) (size : Nat) : Prop where
  type : bald_elf_abi.Rela.rtype r = ok bald_elf_types.R_X86_64_NONE
  symbol : ∃ n, bald_elf_abi.Rela.sym r = ok n ∧ (S.layout.lld = true ∨
    bald_reloc_recovery.preflight.none S.obj S.job S.layout (UScalar.cast .Usize n, r.r_offset) = ok (.Ok ()))
  room : (core.num.Usize.wrapping_sub (UScalar.cast .Usize r.r_offset) S.base).val ≤ size
  unedited : r.r_offset.val < S.first_edit.val ∨ Unedited S r

/-- The symbol is weak and undefined, so its address is zero. -/
structure Absent (M : Bool) (look : Lookups L) (l : L) (S : Section (σ := σ)) (r : bald_elf_abi.Rela) (t n : Std.U32)
    (k : Std.Usize) (a : Std.I64) : Prop extends Record S r t n k where
  kind : t ≠ bald_elf_types.R_X86_64_NONE
  count : n.val < S.values.val.length
  live : S.debug = none ∨ ∃ g, S.debug = some g ∧
    bald_output_debug_relocs.Tombstones.value g S.obj S.layout S.resolution S.job (UScalar.cast .Usize n) = ok none
  own : look.merges l (UScalar.cast .Usize n) = ok false
  value : bald_output_apply_merge.symbol_value M S.obj S.values S.symbol_flags n = ok (.Ok (0#u64, false))
  /-- The section of the symbol was not discarded, and no library has to supply it. -/
  flag : ∃ f, S.symbol_flags.val[n.val]? = some f ∧ f &&& bald_input_types.symbol_flags.DISCARDED = 0#u8
  forced : bald_output_apply_routing.forced_import_field S.obj S.resolution S.layout S.job n t = ok false
  tls : row.Section.tls_offset S t n 0#u64 = ok 0#u64
  calls : S.weak_calls = false
  addend : row.Section.moved_addend S r k n = ok a
  unedited : r.r_offset.val < S.first_edit.val ∨ Unedited S r

variable {S : Section (σ := σ)} {r : bald_elf_abi.Rela} {t n : Std.U32} {k : Std.Usize} {a : Std.I64} {s : Slice Std.U8}
  {M : Bool} {look : Lookups L} {l : L}

/-- The loop passes over such a record. -/
theorem row_quiet (D I d : Bool) (q : Quiet S r s.val.length) :
    row.Section.direct S s r = ok (false, s) ∧ row.Section.row M D I look S l d s r = ok (.Ok false, l, d, s) := by
  constructor
  · have h : (bald_elf_types.R_X86_64_NONE != bald_elf_types.R_X86_64_64) = true := by
      simp [bald_elf_types.R_X86_64_NONE, bald_elf_types.R_X86_64_64]
    have narrow : (bald_elf_types.R_X86_64_NONE != bald_elf_types.R_X86_64_32) = true := by decide +kernel
    by_cases on_ : S.direct_words = true
    · simp only [row.Section.direct, on_, q.type, h, narrow, ite_true, bind_ok]
    · simp only [row.Section.direct, on_, ite_false, Bool.false_eq_true]
  · refine row_kept D I d q.unedited ?_
    have x : ¬ core.num.Usize.wrapping_sub (UScalar.cast .Usize r.r_offset) S.base > Slice.len s := by
      have := q.room; simp [UScalar.lt_equiv] at this ⊢; omega
    obtain ⟨n, sym, way⟩ := q.symbol
    have only_ : row.Section.symbol_only S n r.r_offset = ok (.Ok false) := by
      rcases way with h | h
      · simp only [row.Section.symbol_only, h, ite_true]
      · unfold row.Section.symbol_only
        split
        · rfl
        · simp only [lift, h, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok]
    simp only [row.Section.general, lift, x, q.type, sym, only_, bind_ok, bind_tc_ok, ite_true, ite_false]

theorem general_absent (D I d : Bool) (p : Absent M look l S r t n k a) (room : k.val ≤ s.val.length) {u : Slice Std.U8} {q : core.result.Result Bool anyhow.Error}
    (put : row.Section.store M I S s r k n ⟨0#i64, a⟩ = ok (q, u)) :
    row.Section.general M D I look S l d s r = ok (q, l, d, u) := by
  have x : ¬ k > Slice.len s := by simp [UScalar.lt_equiv]; omega
  have y : ¬ (UScalar.cast .Usize n : Std.Usize) ≥ Slice.len S.values := by have := p.count; simp [UScalar.le_equiv]; omega
  have dead : row.Section.dead S n = ok none := by
    rcases p.live with h | ⟨g, h, none_⟩
    · simp only [row.Section.dead, h]
    · simp only [row.Section.dead, h, none_, bald_input_types.SymbolId.index, bind_ok, bind_tc_ok]
  obtain ⟨f, flag, kept⟩ := p.flag
  have b : Slice.index_usize S.symbol_flags (UScalar.cast .Usize n) = ok f := fetch _ _ _ (by rw [number]; exact flag)
  have zero : (UScalar.hcast .I64 0#u64 : Std.I64) = 0#i64 := by rfl
  have ops : row.Section.operands S t n 0#u64 a = ok ⟨0#i64, a⟩ := by
    simp only [row.Section.operands, p.tls, zero, p.calls, lift, bne_self_eq_false, bind_ok, bind_tc_ok, ite_false, Bool.false_eq_true]
  have none_ : row.Section.absent look S l d s t r.r_offset k n a = ok (.Ok (some ⟨0#i64, a⟩), l, d, s) := by
    simp only [row.Section.absent, bald_input_types.SymbolId.index, b, kept, p.forced, ops, lift, bind_ok, bind_tc_ok, ite_true, ite_false, Bool.false_eq_true]
  simp only [row.Section.general, lift, p.offset, x, p.type, p.kind, p.symbol, bald_input_types.SymbolId.from_u32,
    bald_input_types.SymbolId.index, y, dead, uncurry, core.result.Result.Insts.CoreOpsTry.branch, p.own, p.value, p.addend, none_, put,
    bne_self_eq_false, bind_ok, bind_tc_ok, ite_true, ite_false, Bool.false_eq_true]

theorem Absent.address (p : Absent M look l S r t n k a) : DirectAddress S n 0#i64 := by
  intro f w flag free read
  have e := ordinary_value M flag free read p.value
  rw [← e]
  rfl

/-- A field of such a symbol, with the reference's value for address zero. -/
theorem absent_step (D I d : Bool) (p : Absent M look l S r t n k a) (same : S.values.val.length = S.symbol_flags.val.length)
    (m : SystemLink.Meaning) (field old : Nat) {rule : SystemLink.Rule}
    (known : SystemLink.X86.rule t.val = some rule) (finds : Finds s (input S r t n k 0#i64 a) m t.val)
    (place : At (input S r t n k 0#i64 a).place field)
    (holds : rule.holds (SystemLink.reduce rule.fit (rule.value.compute m a.val field)) = true)
    (small : old < 2 ^ (8 * rule.width)) (big : Roomy s) (room : k.val + rule.width ≤ s.val.length) :
    ∃ u : Slice Std.U8, u.val = s.val.setSlice! k.val (stored rule m a.val field old) ∧ (row.Section.direct S s r = ok (true, u) ∨
      row.Section.direct S s r = ok (false, s) ∧ row.Section.row M D I look S l d s r = ok (.Ok false, l, d, u)) := by
  obtain ⟨u, put, is⟩ := store_written M I p.toRecord m field old known finds place holds small big room
  rcases direct_field (s := s) p.toRecord same p.address p.addend with h | ⟨u', run, direct⟩
  · exact ⟨u, is, .inr ⟨h, row_kept D I d p.unedited (general_absent D I d p (by omega) put)⟩⟩
  · exact ⟨u', (direct.agrees m field old known finds small).1, .inl run⟩

#print axioms row_quiet
#print axioms absent_step

end Apply
