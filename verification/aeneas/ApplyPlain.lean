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

/-- Bytes and range check of a successful direct write, before relating the
symbol and the addend to the reference. -/
def AbsoluteField (s u : Slice Std.U8) (k : Std.Usize) (t : Std.U32) (v a : Std.I64) : Prop :=
  let word := core.num.I64.wrapping_add v a
  (t = bald_elf_types.R_X86_64_64 ∧ u.val = s.val.setSlice! k.val (little 8 (IScalar.hcast .U64 word).val)) ∨
  (t = bald_elf_types.R_X86_64_32 ∧ ¬ IScalar.hcast .U64 word > UScalar.cast .U64 core.num.U32.MAX ∧
    u.val = s.val.setSlice! k.val (little 4 (IScalar.hcast .U32 word).val))

/-- A zero in the value table alone cannot rule out a tombstone. -/
def LocalDefinition (S : Section (σ := σ)) (i : Std.Usize) : Prop :=
  i.val < S.obj.first_global.val ∧ ∃ sym, S.obj.symbols.val[i.val]? = some sym ∧ sym.st_shndx ≠ bald_elf_abi.SHN_UNDEF

omit [ForeignCalls σ] in
private theorem local_total (S : Section (σ := σ)) (i : Std.Usize) :
    ∃ b, row.Section.local_definition S i = ok b ∧ (b = true → LocalDefinition S i) := by
  unfold row.Section.local_definition
  split
  · exact ⟨false, rfl, by simp⟩
  next local_ =>
    have inside : i.val < S.obj.first_global.val := by simp [UScalar.le_equiv] at local_; omega
    have read : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_elf_abi.Sym) S.obj.symbols i =
        ok (S.obj.symbols.val[i.val]?) := by simp [core.slice.Slice.get]
    cases h : S.obj.symbols.val[i.val]? with
    | none =>
      rw [h] at read
      simp only [read, bind_ok, bind_tc_ok]
      exact ⟨false, rfl, by simp⟩
    | some sym =>
      rw [h] at read
      simp only [read, bald_elf_abi.Sym.is_undef, bind_ok, bind_tc_ok]
      refine ⟨_, rfl, fun defined => ⟨inside, sym, h, ?_⟩⟩
      simpa using defined

/-- Conditions and bytes established by a successful direct write. -/
structure DirectWrite (S : Section (σ := σ)) (s : Slice Std.U8) (r : bald_elf_abi.Rela) (t n : Std.U32)
    (k : Std.Usize) (f : Std.U8) (w : Std.U64) (u : Slice Std.U8) : Prop where
  enabled : S.direct_words = true
  room : k.val + 8 ≤ s.val.length
  flag : S.symbol_flags.val[n.val]? = some f
  free : f &&& SPECIAL = 0#u8
  read : S.values.val[n.val]? = some w
  zero : w = 0#u64 → LocalDefinition S (UScalar.cast .Usize n)
  run : row.Section.direct S s r = ok (true, u)
  field : AbsoluteField s u k t (UScalar.hcast .I64 w) r.r_addend

omit [ForeignCalls σ] in
/-- Each direct write uses the address table, checks the flags and leaves
the field intact if the unsigned 32-bit value would overflow. -/
theorem direct_word (rec : Record S r t n k) (same : S.values.val.length = S.symbol_flags.val.length) :
    row.Section.direct S s r = ok (false, s) ∨ ∃ f w u, DirectWrite S s r t n k f w u := by
  by_cases on_ : S.direct_words = true
  case neg => left; simp only [row.Section.direct, on_, ite_false, Bool.false_eq_true]
  by_cases code : t = bald_elf_types.R_X86_64_64 ∨ t = bald_elf_types.R_X86_64_32
  case neg =>
    obtain ⟨wide, narrow⟩ := not_or.mp code
    have w : (t != bald_elf_types.R_X86_64_64) = true := by simpa using wide
    have d : (t != bald_elf_types.R_X86_64_32) = true := by simpa using narrow
    left; simp only [row.Section.direct, on_, rec.type, w, d, bind_ok, ite_true]
  have wide : bald_elf_types.R_X86_64_64 ≠ bald_elf_types.R_X86_64_32 := by decide +kernel
  have narrow : (bald_elf_types.R_X86_64_32 != bald_elf_types.R_X86_64_64) = true := by decide +kernel
  by_cases room : k.val + 8 ≤ s.val.length
  case neg =>
    left
    have out : row.fits s k 8#usize = ok false := by
      rw [fits_any]; exact congrArg ok (decide_eq_false room)
    rcases code with c | c <;> simp only [row.Section.direct, on_, rec.type, c, narrow, rec.offset, out,
          lift, bne_self_eq_false, bind_ok, bind_tc_ok, ite_true, ite_false, Bool.false_eq_true]
  have in_ : row.fits s k 8#usize = ok true := fits_at (w := 8#usize) room
  cases flag : S.symbol_flags.val[n.val]? with
  | none =>
    left
    have g : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) S.symbol_flags (UScalar.cast .Usize n) = ok none := by
      simp [core.slice.Slice.get, number, flag]
    rcases code with c | c <;> simp only [row.Section.direct, on_, rec.type, c, narrow, rec.offset, in_, rec.symbol, g,
          lift, bne_self_eq_false, bind_ok, bind_tc_ok, ite_true, ite_false, Bool.false_eq_true]
  | some f =>
    have g : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) S.symbol_flags (UScalar.cast .Usize n) = ok (some f) := by
      simp [core.slice.Slice.get, number, flag]
    have inside : n.val < S.values.val.length := by rw [same]; exact (List.getElem?_eq_some_iff.mp flag).1
    by_cases plain : f &&& SPECIAL = 0#u8
    case neg =>
      left
      have set_ : (f &&& SPECIAL != 0#u8) = true := by simpa using plain
      rcases code with c | c <;> simp only [row.Section.direct, on_, rec.type, c, narrow, rec.offset, in_, rec.symbol, g, set_,
          lift, bne_self_eq_false, bind_ok, bind_tc_ok, ite_true, ite_false, Bool.false_eq_true]
    let w : Std.U64 := S.values.val[n.val]'inside
    have read : Slice.index_usize S.values (UScalar.cast .Usize n) = ok w := by
      simp [w, Slice.index_usize, number, List.getElem?_eq_getElem inside]
    obtain ⟨defined, check, local_⟩ := local_total S (UScalar.cast .Usize n)
    by_cases skip : w = 0#u64 ∧ defined = false
    · left
      rcases code with c | c <;> simp only [row.Section.direct, on_, rec.type, c, narrow, rec.offset, in_, rec.symbol, g,
        plain, read, bald_input_types.SymbolValue.resolved_value, skip.1, check, skip.2,
          lift, bne_self_eq_false, bind_ok, bind_tc_ok, ite_true, ite_false, Bool.false_eq_true]
    have valid : defined = true ∨ w ≠ 0#u64 := by
      cases d : defined
      · exact .inr (fun z => skip ⟨z, d⟩)
      · exact .inl rfl
    have live : w = 0#u64 → LocalDefinition S (UScalar.cast .Usize n) :=
      fun z => local_ (valid.resolve_right (fun h => h z))
    let word := core.num.I64.wrapping_add (UScalar.hcast .I64 w) r.r_addend
    rcases code with c | c
    · obtain ⟨u, put, is⟩ := write64 s k (IScalar.hcast .U64 word) room
      right
      refine ⟨f, w, u, on_, room, flag, plain, List.getElem?_eq_getElem inside, live, ?_, .inl ⟨c, is⟩⟩
      unfold word at put
      rcases valid with d | d <;>
        simp only [row.Section.direct, on_, rec.type, c, wide, rec.offset, in_, rec.symbol, g, plain, read,
          bald_input_types.SymbolValue.resolved_value, check, d, put,
          lift, bne_self_eq_false, bind_ok, bind_tc_ok, ite_true, ite_false, ite_self, Bool.false_eq_true]
    · by_cases high : IScalar.hcast .U64 word > UScalar.cast .U64 core.num.U32.MAX
      · left
        unfold word at high
        rcases valid with d | d <;>
          simp only [row.Section.direct, on_, rec.type, c, narrow, rec.offset, in_, rec.symbol, g, plain, read,
            bald_input_types.SymbolValue.resolved_value, check, d, high,
            lift, bne_self_eq_false, bind_ok, bind_tc_ok, ite_true, ite_false, ite_self, Bool.false_eq_true]
      · obtain ⟨u, put, is⟩ := write32 s k (IScalar.hcast .U32 word) (by omega)
        right
        refine ⟨f, w, u, on_, room, flag, plain, List.getElem?_eq_getElem inside, live, ?_, .inr ⟨c, high, is⟩⟩
        unfold word at put high
        rcases valid with d | d <;>
          simp only [row.Section.direct, on_, rec.type, c, narrow, rec.offset, in_, rec.symbol, g, plain, read,
            bald_input_types.SymbolValue.resolved_value, check, d, put, high,
            lift, bne_self_eq_false, bind_ok, bind_tc_ok, ite_true, ite_false, ite_self, Bool.false_eq_true]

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

/-- Both shortcuts implement the reference's field and only succeed on
values that fit. The latter matters when checking refused relocations. -/
theorem AbsoluteField.agrees {u : Slice Std.U8} (p : AbsoluteField s u k t v a)
    (m : SystemLink.Meaning) (field old : Nat) {rule : SystemLink.Rule}
    (known : SystemLink.X86.rule t.val = some rule) (finds : Finds s (input S r t n k v a) m t.val)
    (small : old < 2 ^ (8 * rule.width)) :
    u.val = s.val.setSlice! k.val (stored rule m a.val field old) ∧
      rule.holds (SystemLink.reduce rule.fit (rule.value.compute m a.val field)) = true := by
  rcases p with ⟨code, put⟩ | ⟨code, low, put⟩
  · have one : t.val = 1 := by rw [code]; simp [bald_elf_types.R_X86_64_64]
    rw [one] at known finds
    cases known
    constructor
    · rw [put, stored_whole _ 8 (by decide) _ _ _ _ _ small, (Is.add (v := v) finds.2 (Is.self a)).word64]; rfl
    · simp [SystemLink.Rule.holds, SystemLink.Rule.whole, CoreLink.Patch.Fit.within, Int.emod_one]
  · have ten : t.val = 10 := by rw [code]; simp [bald_elf_types.R_X86_64_32]
    rw [ten] at known finds
    cases known
    have sum := Is.add (v := v) finds.2 (Is.self a)
    constructor
    · rw [put, stored_whole _ 4 (by decide) _ _ _ _ _ small, sum.word32]; rfl
    · rw [gt_iff_lt, UScalar.lt_equiv, sum.word64] at low
      have top : (UScalar.cast .U64 core.num.U32.MAX : Std.U64).val = 2 ^ 32 - 1 := by decide +kernel
      rw [top] at low
      simp only [CoreLink.Patch.word] at low
      simp only [SystemLink.Rule.holds, SystemLink.Rule.whole, SystemLink.Value.compute, CoreLink.Patch.Fit.within,
        SystemLink.reduce, Nat.cast_one, Int.emod_one, beq_self_eq_true, Bool.and_true, decide_eq_true_eq]
      norm_num at low ⊢
      omega

/-- For ordinary symbols the value table already contains the
address used by the row. This also covers a local definition at zero. -/
def DirectAddress (S : Section (σ := σ)) (n : Std.U32) (v : Std.I64) : Prop :=
  ∀ {f : Std.U8} {w : Std.U64}, S.symbol_flags.val[n.val]? = some f → f &&& SPECIAL = 0#u8 →
    S.values.val[n.val]? = some w → UScalar.hcast .I64 w = v

theorem Plain.address (p : Plain M look l S r t n k v a) : DirectAddress S n v := by
  intro f w flag free read
  obtain ⟨x, y, get, _, tls, value⟩ := p.value
  have e := ordinary_value M flag free read get
  subst e
  have b : Slice.index_usize S.symbol_flags (UScalar.cast .Usize n) = ok f := fetch _ _ _ (by rw [number]; exact flag)
  have z : f &&& bald_input_types.symbol_flags.TLS = 0#u8 := ordinary free (by simp [SPECIAL, bald_input_types.symbol_flags.MERGE, bald_input_types.symbol_flags.DISCARDED, bald_input_types.symbol_flags.TLS, bald_input_types.symbol_flags.DEFERRED, bald_input_types.symbol_flags.UNBOUND_IMPORT, bald_input_types.symbol_flags.RECOVER_DISCARDED])
  have same : x = y := by
    simp only [row.Section.tls_offset, bald_input_types.SymbolId.index, b, z, lift, bind_ok, bind_tc_ok, ite_true, ite_self] at tls
    simpa using tls
  rw [same, value]

theorem direct_field (rec : Record S r t n k) (same : S.values.val.length = S.symbol_flags.val.length)
    (address : DirectAddress S n v) (addend : row.Section.moved_addend S r k n = ok a) :
    row.Section.direct S s r = ok (false, s) ∨ ∃ u, row.Section.direct S s r = ok (true, u) ∧ AbsoluteField s u k t v a := by
  rcases direct_word (s := s) rec same with h | ⟨_, _, u, hit⟩
  · exact .inl h
  · have raw : r.r_addend = a := by simpa only [row.Section.moved_addend, hit.enabled, ite_true, Result.ok.injEq] using addend
    have is := hit.field
    rw [address hit.flag hit.free hit.read, raw] at is
    exact .inr ⟨u, hit.run, is⟩

/-- The loop's two ways to deal with a record, for an ordinary symbol. -/
theorem field_step (D I d : Bool) (p : Plain M look l S r t n k v a) (same : S.values.val.length = S.symbol_flags.val.length)
    (m : SystemLink.Meaning) (field old : Nat) {rule : SystemLink.Rule}
    (known : SystemLink.X86.rule t.val = some rule) (finds : Finds s (input S r t n k v a) m t.val)
    (place : At (input S r t n k v a).place field)
    (holds : rule.holds (SystemLink.reduce rule.fit (rule.value.compute m a.val field)) = true)
    (small : old < 2 ^ (8 * rule.width)) (big : Roomy s) (room : k.val + rule.width ≤ s.val.length) :
    ∃ u : Slice Std.U8, u.val = s.val.setSlice! k.val (stored rule m a.val field old) ∧ (row.Section.direct S s r = ok (true, u) ∨
      row.Section.direct S s r = ok (false, s) ∧ row.Section.row M D I look S l d s r = ok (.Ok false, l, d, u)) := by
  obtain ⟨u, put, is⟩ := store_written M I p.toRecord m field old known finds place holds small big room
  rcases direct_field (s := s) p.toRecord same p.address p.addend with h | ⟨u', run, direct⟩
  · exact ⟨u, is, .inr ⟨h, row_plain D I d p (by omega) put⟩⟩
  · exact ⟨u', (direct.agrees m field old known finds small).1, .inl run⟩

#print axioms field_step
end Apply
