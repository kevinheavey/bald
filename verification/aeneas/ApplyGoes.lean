import ApplyAbsent

/-! What a record does with the operands that Bald finds for its symbol, for symbols that the file has and for those that it takes from a library. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
set_option linter.unusedSimpArgs false

namespace Apply
variable {σ : Type} [Foreign σ] [ForeignCalls σ] {L : Type}

/-- The symbol has no address of its own: a library has it, or nobody. A call goes to `w`, the entry of the PLT if there is one, and everything else gets zero. -/
structure Imported (M : Bool) (look : Lookups L) (l : L) (S : Section (σ := σ)) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (w a : Std.I64) : Prop extends Record S r t n k where
  kind : t ≠ bald_elf_types.R_X86_64_NONE
  count : n.val < S.values.val.length
  live : S.debug = none ∨ ∃ g, S.debug = some g ∧
    bald_output_debug_relocs.Tombstones.value g S.obj S.layout S.resolution S.job (UScalar.cast .Usize n) = ok none
  own : look.merges l (UScalar.cast .Usize n) = ok false
  value : bald_output_apply_merge.symbol_value M S.obj S.values S.symbol_flags n = ok (.Ok (0#u64, false))
  flag : ∃ f, S.symbol_flags.val[n.val]? = some f ∧ f &&& bald_input_types.symbol_flags.DISCARDED = 0#u8
  forced : bald_output_apply_routing.forced_import_field S.obj S.resolution S.layout S.job n t = ok false
  tls : row.Section.tls_offset S t n 0#u64 = ok 0#u64
  calls : (if S.weak_calls then row.Section.weak_call S t n else ok 0#i64) = ok w
  addend : row.Section.moved_addend S r k n = ok a
  unedited : r.r_offset.val < S.first_edit.val ∨ Unedited S r

/-- The row of this record stores with the operands `v` and `a`. -/
structure Goes (M : Bool) (look : Lookups L) (l : L) (S : Section (σ := σ)) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (v a : Std.I64) : Prop extends Record S r t n k where
  addend : row.Section.moved_addend S r k n = ok a
  /-- The short path for absolute words finds the same address. -/
  direct : t = bald_elf_types.R_X86_64_64 ∨ t = bald_elf_types.R_X86_64_32 → DirectAddress S n v
  row : ∀ (D I d : Bool) (s u : Slice Std.U8) (q : core.result.Result Bool anyhow.Error), k.val ≤ s.val.length → row.Section.store M I S s r k n ⟨v, a⟩ = ok (q, u) →
    row.Section.row M D I look S l d s r = ok (q, l, d, u)

variable {S : Section (σ := σ)} {r : bald_elf_abi.Rela} {t n : Std.U32} {k : Std.Usize} {v w a : Std.I64} {s : Slice Std.U8} {M : Bool} {look : Lookups L} {l : L}

theorem Plain.goes (p : Plain M look l S r t n k v a) : Goes M look l S r t n k v a :=
  { p.toRecord with addend := p.addend, direct := fun _ => p.address, row := fun D I d _ _ _ room put => row_plain D I d p room put }

theorem Imported.taken (p : Imported M look l S r t n k w a) (words : t = bald_elf_types.R_X86_64_64 ∨ t = bald_elf_types.R_X86_64_32 → w = 0#i64) : Goes M look l S r t n k w a := by
  refine { p.toRecord with addend := p.addend, direct := fun e => ?_, row := fun D I d s u q room put => row_kept D I d p.unedited ?_ }
  · rw [words e]
    intro f w flag free read
    rw [← ordinary_value M flag free read p.value]
    rfl
  have x : ¬ k > Slice.len s := by simp [UScalar.lt_equiv]; omega
  have y : ¬ (UScalar.cast .Usize n : Std.Usize) ≥ Slice.len S.values := by have := p.count; simp [UScalar.le_equiv]; omega
  have dead : row.Section.dead S n = ok none := by
    rcases p.live with h | ⟨g, h, none_⟩
    · simp only [row.Section.dead, h]
    · simp only [row.Section.dead, h, none_, bald_input_types.SymbolId.index, bind_ok, bind_tc_ok]
  obtain ⟨f, flag, kept⟩ := p.flag
  have b : Slice.index_usize S.symbol_flags (UScalar.cast .Usize n) = ok f := fetch _ _ _ (by rw [number]; exact flag)
  have zero : (UScalar.hcast .I64 0#u64 : Std.I64) = 0#i64 := by rfl
  have ops : row.Section.operands S t n 0#u64 a = ok ⟨w, a⟩ := by
    have calls := p.calls
    cases h : S.weak_calls with
    | true =>
      simp only [h, ite_true] at calls
      simp only [row.Section.operands, p.tls, zero, h, calls, lift, bne_self_eq_false, bind_ok, bind_tc_ok, ite_true, ite_false, Bool.false_eq_true]
    | false =>
      simp only [h, ite_false, Bool.false_eq_true, Result.ok.injEq] at calls
      simp only [row.Section.operands, p.tls, zero, h, ← calls, lift, bne_self_eq_false, bind_ok, bind_tc_ok, ite_false, Bool.false_eq_true]
  have none_ : row.Section.absent look S l d s t r.r_offset k n a = ok (.Ok (some ⟨w, a⟩), l, d, s) := by
    simp only [row.Section.absent, bald_input_types.SymbolId.index, b, kept, p.forced, ops, lift, bind_ok, bind_tc_ok, ite_true, ite_false, Bool.false_eq_true]
  simp only [row.Section.general, lift, p.offset, x, p.type, p.kind, p.symbol, bald_input_types.SymbolId.from_u32,
    bald_input_types.SymbolId.index, y, dead, uncurry, core.result.Result.Insts.CoreOpsTry.branch, p.own, p.value, p.addend, none_, put,
    bne_self_eq_false, bind_ok, bind_tc_ok, ite_true, ite_false, Bool.false_eq_true]

/-- A turn of the loop that writes the field of such a record. -/
theorem Goes.field (p : Goes M look l S r t n k v a) (D I d : Bool) (same : S.values.val.length = S.symbol_flags.val.length)
    (m : SystemLink.Meaning) (field old : Nat) {rule : SystemLink.Rule}
    (known : SystemLink.X86.rule t.val = some rule) (finds : Finds s (input S r t n k v a) m t.val)
    (place : At (input S r t n k v a).place field)
    (holds : rule.holds (SystemLink.reduce rule.fit (rule.value.compute m a.val field)) = true)
    (small : old < 2 ^ (8 * rule.width)) (big : Roomy s) (room : k.val + rule.width ≤ s.val.length) :
    ∃ u : Slice Std.U8, u.val = s.val.setSlice! k.val (stored rule m a.val field old) ∧ (row.Section.direct S s r = ok (true, u) ∨
      row.Section.direct S s r = ok (false, s) ∧ row.Section.row M D I look S l d s r = ok (.Ok false, l, d, u)) := by
  obtain ⟨u, put, is⟩ := store_written M I p.toRecord m field old known finds place holds small big room
  by_cases word : t = bald_elf_types.R_X86_64_64 ∨ t = bald_elf_types.R_X86_64_32
  · rcases direct_field (s := s) p.toRecord same (p.direct word) p.addend with h | ⟨u', run, direct⟩
    · exact ⟨u, is, .inr ⟨h, p.row D I d s u _ (by omega) put⟩⟩
    · exact ⟨u', (direct.agrees m field old known finds small).1, .inl run⟩
  · refine ⟨u, is, .inr ⟨?_, p.row D I d s u _ (by omega) put⟩⟩
    rcases direct_word (s := s) p.toRecord same with h | ⟨_, _, _, hit⟩
    · exact h
    · rcases hit.field with e | e <;> exact absurd (by first | exact .inl e.1 | exact .inr e.1) word

/-- A word of 8 bytes is always written, also one that the loader replaces. -/
theorem pointer_written (I : Bool) {i : ApplyInput (σ := σ)} (code : i.rtype = bald_elf_types.R_X86_64_64) {b : Bool} (found : i.layout.applied_symbolic_word i.obj i.resolution i.job i.sym_idx = ok b)
    (big : Roomy s) (room : i.off.val + 8 ≤ s.val.length) : ∃ (u : Slice Std.U8) (w : Nat), apply I s i = ok (.Ok false, u) ∧ u.val = s.val.setSlice! i.off.val (little 8 w) := by
  have word := Apply.code (t := i.rtype) (n := 1) (by rw [code]; simp [bald_elf_types.R_X86_64_64]) (by decide)
  have e : apply I s i = basic.apply I s i .Absolute64 := by enter word big room
  rw [e]
  have all : ∀ x : Std.I64, ∃ u : Slice Std.U8, bald_output_apply_util.write64_at_off s i.off (IScalar.hcast .U64 x) = ok u ∧ u.val = s.val.setSlice! i.off.val (little 8 (IScalar.hcast .U64 x : Std.U64).val) :=
    fun x => write64 s i.off _ room
  cases b with
  | true =>
    cases h : i.layout.lld with
    | true =>
      obtain ⟨u, put, is⟩ := all i.rela.r_addend
      exact ⟨u, _, by simp only [basic.apply, found, h, put, lift, bind_ok, bind_tc_ok, ite_true], is⟩
    | false =>
      obtain ⟨u, put, is⟩ := all 0#i64
      exact ⟨u, _, by simp only [basic.apply, found, h, put, lift, bind_ok, bind_tc_ok, ite_true, ite_false, Bool.false_eq_true], is⟩
  | false =>
    obtain ⟨u, put, is⟩ := all (core.num.I64.wrapping_add i.symbol i.addend)
    exact ⟨u, _, by simp only [basic.apply, found, put, lift, bind_ok, bind_tc_ok, ite_false, Bool.false_eq_true], is⟩

/-- So a record for such a word stores something there. -/
theorem pointer_stored (M I : Bool) (rec : Record S r bald_elf_types.R_X86_64_64 n k) {b : Bool} (found : S.layout.applied_symbolic_word S.obj S.resolution S.job (UScalar.cast .Usize n) = ok b)
    (big : Roomy s) (room : k.val + 8 ≤ s.val.length) : ∃ (u : Slice Std.U8) (w : Nat), row.Section.store M I S s r k n ⟨v, a⟩ = ok (.Ok false, u) ∧ u.val = s.val.setSlice! k.val (little 8 w) := by
  cases M with
  | false =>
    obtain ⟨u, w, run, is⟩ := pointer_written (s := s) I (i := input S r bald_elf_types.R_X86_64_64 n k v a) rfl found big room
    rcases store_paths (v := v) (a := a) (s := s) I rec big with e | ⟨codes, _⟩
    · exact ⟨u, w, by rw [e]; exact run, is⟩
    · exact absurd codes (by simp [bald_elf_types.R_X86_64_64, bald_elf_types.R_X86_64_PC32, bald_elf_types.R_X86_64_PLT32])
  | true =>
    obtain ⟨u, put, is⟩ := write64 s k (IScalar.hcast .U64 (core.num.I64.wrapping_add v a)) room
    refine ⟨u, _, ?_, is⟩
    unfold row.Section.store
    simp only [rec.type, bind_ok, bind_tc_ok, ite_true, fits_at (w := 8#usize) room, lift, put]

#print axioms pointer_stored
#print axioms Imported.taken
#print axioms Goes.field
end Apply
