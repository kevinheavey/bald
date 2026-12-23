import ApplyRow

/-! A relocation against an ordinary symbol, through the whole row. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
set_option linter.unusedSimpArgs false

namespace Apply
variable {σ : Type} [Foreign σ] [ForeignCalls σ] {L : Type}

/-- The section lost no bytes at this field, and its branch was not flipped. -/
structure Unedited (S : Section (σ := σ)) (r : bald_elf_abi.Rela) : Prop where
  kept : S.deletions = none ∨ ∃ x, S.deletions = some x ∧ bald_layout_placement.SectionDels.erased x r.r_offset = ok false
  flip : S.jump_flip = none ∨ ∃ x, S.jump_flip = some x ∧ x.offset ≠ r.r_offset

/-- The symbol has an address of its own: `v` in this field. -/
structure Plain (M : Bool) (look : Lookups L) (l : L) (S : Section (σ := σ)) (r : bald_elf_abi.Rela) (t n : Std.U32)
    (k : Std.Usize) (v a : Std.I64) : Prop extends Record S r t n k where
  kind : t ≠ bald_elf_types.R_X86_64_NONE
  count : n.val < S.values.val.length
  live : S.debug = none ∨ ∃ g, S.debug = some g ∧
    bald_output_debug_relocs.Tombstones.value g S.obj S.layout S.resolution S.job (UScalar.cast .Usize n) = ok none
  own : look.merges l (UScalar.cast .Usize n) = ok false
  value : ∃ w x, bald_output_apply_merge.symbol_value M S.obj S.values S.symbol_flags n = ok (.Ok (w, false)) ∧ w ≠ 0#u64 ∧
    row.Section.tls_offset S t n w = ok x ∧ UScalar.hcast .I64 x = v
  nonzero : v ≠ 0#i64
  addend : row.Section.moved_addend S r k n = ok a
  unedited : r.r_offset.val < S.first_edit.val ∨ Unedited S r

variable {S : Section (σ := σ)} {r : bald_elf_abi.Rela} {t n : Std.U32} {k : Std.Usize} {v a : Std.I64} {s : Slice Std.U8}
  {M : Bool} {look : Lookups L} {l : L}

theorem number (n : Std.U32) : (UScalar.cast .Usize n : Std.Usize).val = n.val := by simp

theorem general_plain (D I d : Bool) (p : Plain M look l S r t n k v a) (room : k.val ≤ s.val.length) {u : Slice Std.U8} {q : core.result.Result Bool anyhow.Error}
    (put : row.Section.store M I S s r k n ⟨v, a⟩ = ok (q, u)) :
    row.Section.general M D I look S l d s r = ok (q, l, d, u) := by
  have x : ¬ k > Slice.len s := by simp [UScalar.lt_equiv]; omega
  have y : ¬ (UScalar.cast .Usize n : Std.Usize) ≥ Slice.len S.values := by have := p.count; simp [UScalar.le_equiv]; omega
  have dead : row.Section.dead S n = ok none := by
    rcases p.live with h | ⟨g, h, none_⟩
    · simp only [row.Section.dead, h]
    · simp only [row.Section.dead, h, none_, bald_input_types.SymbolId.index, bind_ok, bind_tc_ok]
  obtain ⟨w, z, get, some_, tls, is⟩ := p.value
  have ops : row.Section.operands S t n w a = ok ⟨v, a⟩ := by
    have nz : (v != 0#i64) = true := by simpa using p.nonzero
    simp only [row.Section.operands, tls, is, lift, nz, bind_ok, bind_tc_ok, ite_true]
  have wz : (w != 0#u64) = true := by simpa using some_
  simp only [row.Section.general, lift, p.offset, x, p.type, p.kind, p.symbol, bald_input_types.SymbolId.from_u32,
    bald_input_types.SymbolId.index, y, dead, uncurry, core.result.Result.Insts.CoreOpsTry.branch, p.own, get, p.addend, wz, ops, put,
    bind_ok, bind_tc_ok, ite_true, ite_false, Bool.false_eq_true]

/-- Without an edit at this record, its symbol decides alone. -/
theorem row_kept (D I d : Bool) (unedited : r.r_offset.val < S.first_edit.val ∨ Unedited S r) {l' : L} {d' : Bool} {u : Slice Std.U8}
    {q : core.result.Result Bool anyhow.Error} (rest : row.Section.general M D I look S l d s r = ok (q, l', d', u)) :
    row.Section.row M D I look S l d s r = ok (q, l', d', u) := by
  unfold row.Section.row
  split
  · exact rest
  · rename_i late
    rcases unedited with h | ⟨kept, flip⟩
    · simp [UScalar.lt_equiv] at late; omega
    · have edit : row.Section.edit S s r.r_offset = ok (.Ok .Kept, s) := by
        rcases kept with h | ⟨x, h, stays⟩ <;> rcases flip with g | ⟨y, g, apart⟩ <;> simp_all [row.Section.edit]
      simp only [edit, uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok, rest]

theorem row_plain (D I d : Bool) (p : Plain M look l S r t n k v a) (room : k.val ≤ s.val.length) {u : Slice Std.U8} {q : core.result.Result Bool anyhow.Error}
    (put : row.Section.store M I S s r k n ⟨v, a⟩ = ok (q, u)) :
    row.Section.row M D I look S l d s r = ok (q, l, d, u) :=
  row_kept D I d p.unedited (general_plain D I d p room put)

omit [ForeignCalls σ] in
/-- A debug word that skips the row leaves what the row would. -/
theorem direct_word (rec : Record S r t n k) (same : S.values.val.length = S.symbol_flags.val.length) :
    row.Section.direct S s r = ok (false, s) ∨ S.direct_words = true ∧ t = bald_elf_types.R_X86_64_64 ∧
      k.val + 8 ≤ s.val.length ∧ ∃ (f : Std.U8) (w : Std.U64) (u : Slice Std.U8), S.symbol_flags.val[n.val]? = some f ∧ f &&& SPECIAL = 0#u8 ∧
        S.values.val[n.val]? = some w ∧ w ≠ 0#u64 ∧ row.Section.direct S s r = ok (true, u) ∧
        u.val = s.val.setSlice! k.val (little 8 (IScalar.hcast .U64 (core.num.I64.wrapping_add (UScalar.hcast .I64 w) r.r_addend) : Std.U64).val) := by
  by_cases on_ : S.direct_words = true
  case neg => left; simp only [row.Section.direct, on_, ite_false, Bool.false_eq_true]
  by_cases word : t = bald_elf_types.R_X86_64_64
  case neg =>
    have h : (t != bald_elf_types.R_X86_64_64) = true := by simpa using word
    left; simp only [row.Section.direct, on_, rec.type, h, ite_true, bind_ok]
  have h : (t != bald_elf_types.R_X86_64_64) = false := by simp [word]
  by_cases room : k.val + 8 ≤ s.val.length
  case neg =>
    left
    have out : row.fits s k 8#usize = ok false := by
      rw [fits_any]; exact congrArg ok (decide_eq_false room)
    simp only [row.Section.direct, on_, rec.type, h, rec.offset, out, lift, ite_true, ite_false, bind_ok, bind_tc_ok, Bool.false_eq_true]
  have in_ : row.fits s k 8#usize = ok true := fits_at (w := 8#usize) room
  cases flag : S.symbol_flags.val[n.val]? with
  | none =>
    left
    have g : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) S.symbol_flags (UScalar.cast .Usize n) = ok none := by
      simp [core.slice.Slice.get, number, flag]
    simp only [row.Section.direct, on_, rec.type, h, rec.offset, in_, rec.symbol, g, lift, ite_true, ite_false, bind_ok, bind_tc_ok, Bool.false_eq_true]
  | some f =>
    have g : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) S.symbol_flags (UScalar.cast .Usize n) = ok (some f) := by
      simp [core.slice.Slice.get, number, flag]
    have inside : n.val < S.values.val.length := by rw [same]; exact (List.getElem?_eq_some_iff.mp flag).1
    by_cases plain : f &&& SPECIAL = 0#u8
    case neg =>
      left
      simp only [row.Section.direct, on_, rec.type, h, rec.offset, in_, rec.symbol, g, plain, lift, ite_true, ite_false, bind_ok, bind_tc_ok, Bool.false_eq_true]
    have read : Slice.index_usize S.values (UScalar.cast .Usize n) = ok (S.values.val[n.val]'inside) := by
      simp [Slice.index_usize, number, List.getElem?_eq_getElem inside]
    by_cases zero : (S.values.val[n.val]'inside : Std.U64) = 0#u64
    · left
      simp only [row.Section.direct, on_, rec.type, h, rec.offset, in_, rec.symbol, g, plain, read, zero,
        bald_input_types.SymbolValue.resolved_value, lift, ite_true, ite_false, bind_ok, bind_tc_ok, Bool.false_eq_true]
    · right
      obtain ⟨u, put, is⟩ := write64 s k (IScalar.hcast .U64 (core.num.I64.wrapping_add (UScalar.hcast .I64 (S.values.val[n.val]'inside)) r.r_addend)) room
      refine ⟨on_, word, room, f, S.values.val[n.val]'inside, u, rfl, plain, List.getElem?_eq_getElem inside, zero, ?_, is⟩
      simp only [row.Section.direct, on_, rec.type, h, rec.offset, in_, rec.symbol, g, plain, read, zero, put,
        bald_input_types.SymbolValue.resolved_value, lift, ite_true, ite_false, bind_ok, bind_tc_ok, Bool.false_eq_true]

omit [ForeignCalls σ] in
/-- No bit of `SPECIAL` is in the flags. -/
theorem ordinary {f m : Std.U8} (h : f &&& SPECIAL = 0#u8) (part : SPECIAL.bv &&& m.bv = m.bv) : f &&& m = 0#u8 := by
  apply (UScalar.eq_equiv_bv_eq _ _).mpr
  have h : f.bv &&& SPECIAL.bv = 0#8 := congrArg UScalar.bv h
  change f.bv &&& m.bv = 0#8
  rw [← part, ← BitVec.and_assoc, h, BitVec.zero_and]

omit [ForeignCalls σ] in
theorem ordinary_value {f : Std.U8} {w x : Std.U64} (M : Bool) (flag : S.symbol_flags.val[n.val]? = some f) (free : f &&& SPECIAL = 0#u8)
    (read : S.values.val[n.val]? = some w)
    (get : bald_output_apply_merge.symbol_value M S.obj S.values S.symbol_flags n = ok (.Ok (x, false))) : x = w := by
  have a : Slice.index_usize S.values (UScalar.cast .Usize n) = ok w := by simp [Slice.index_usize, number, read]
  have b : Slice.index_usize S.symbol_flags (UScalar.cast .Usize n) = ok f := fetch _ _ _ (by rw [number]; exact flag)
  have c : f &&& bald_input_types.symbol_flags.MERGE = 0#u8 := ordinary free (by simp [SPECIAL, bald_input_types.symbol_flags.MERGE, bald_input_types.symbol_flags.DISCARDED, bald_input_types.symbol_flags.TLS, bald_input_types.symbol_flags.DEFERRED, bald_input_types.symbol_flags.UNBOUND_IMPORT, bald_input_types.symbol_flags.RECOVER_DISCARDED])
  have e : f &&& bald_input_types.symbol_flags.DEFERRED = 0#u8 := ordinary free (by simp [SPECIAL, bald_input_types.symbol_flags.MERGE, bald_input_types.symbol_flags.DISCARDED, bald_input_types.symbol_flags.TLS, bald_input_types.symbol_flags.DEFERRED, bald_input_types.symbol_flags.UNBOUND_IMPORT, bald_input_types.symbol_flags.RECOVER_DISCARDED])
  have c' : (f &&& bald_input_types.symbol_flags.MERGE != 0#u8) = false := by simp [c]
  have e' : (f &&& bald_input_types.symbol_flags.DEFERRED != 0#u8) = false := by simp [e]
  have run : bald_output_apply_merge.symbol_value M S.obj S.values S.symbol_flags n = ok (.Ok (w, false)) := by
    cases M <;>
      simp only [bald_output_apply_merge.symbol_value, bald_input_types.SymbolId.index, a, b, c', e', lift, uncurry,
        bald_input_types.SymbolValue.get, bind_ok, bind_tc_ok, ite_true, ite_false, Bool.false_eq_true]
  rw [run] at get
  simpa using get.symm

/-- The loop's two ways to deal with a record, for an ordinary symbol. -/
theorem field_step (D I d : Bool) (p : Plain M look l S r t n k v a) (same : S.values.val.length = S.symbol_flags.val.length)
    (words : S.direct_words = true → a = r.r_addend) (m : SystemLink.Meaning) (field old : Nat) {rule : SystemLink.Rule}
    (known : SystemLink.X86.rule t.val = some rule) (finds : Finds s (input S r t n k v a) m t.val)
    (place : At (input S r t n k v a).place field)
    (holds : rule.holds (SystemLink.reduce rule.fit (rule.value.compute m a.val field)) = true)
    (small : old < 2 ^ (8 * rule.width)) (big : Roomy s) (room : k.val + rule.width ≤ s.val.length) :
    ∃ u : Slice Std.U8, u.val = s.val.setSlice! k.val (stored rule m a.val field old) ∧ (row.Section.direct S s r = ok (true, u) ∨
      row.Section.direct S s r = ok (false, s) ∧ row.Section.row M D I look S l d s r = ok (.Ok false, l, d, u)) := by
  obtain ⟨u, put, is⟩ := store_written M I p.toRecord m field old known finds place holds small big room
  rcases direct_word (s := s) p.toRecord same with h | ⟨on_, word, _, f, w, u', flag, free, read, _, run, is'⟩
  · exact ⟨u, is, .inr ⟨h, row_plain D I d p (by omega) put⟩⟩
  · refine ⟨u', ?_, .inl run⟩
    obtain ⟨x, y, get, _, tls, value⟩ := p.value
    have e := ordinary_value M flag free read get
    subst e
    have b : Slice.index_usize S.symbol_flags (UScalar.cast .Usize n) = ok f := fetch _ _ _ (by rw [number]; exact flag)
    have z : f &&& bald_input_types.symbol_flags.TLS = 0#u8 := ordinary free (by simp [SPECIAL, bald_input_types.symbol_flags.MERGE, bald_input_types.symbol_flags.DISCARDED, bald_input_types.symbol_flags.TLS, bald_input_types.symbol_flags.DEFERRED, bald_input_types.symbol_flags.UNBOUND_IMPORT, bald_input_types.symbol_flags.RECOVER_DISCARDED])
    have same : x = y := by
      simp only [row.Section.tls_offset, bald_input_types.SymbolId.index, b, z, lift, bind_ok, bind_tc_ok, ite_true, ite_self] at tls
      simpa using tls
    subst same
    have c : t.val = 1 := by rw [word]; simp [bald_elf_types.R_X86_64_64]
    rw [c] at known finds
    cases known
    rw [is', value, ← words on_, stored_whole _ 8 (by decide) _ _ _ _ _ small, (Is.add (v := v) finds.2 (Is.self a)).word64]; rfl

#print axioms field_step

end Apply
