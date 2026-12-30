import ApplyPlain

/-! Relocations whose symbol is in a merged section, and the ones that
relaxation changed. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
set_option linter.unusedSimpArgs false

namespace Apply
variable {σ : Type} [Foreign σ] [ForeignCalls σ] {L : Type}

/-- The record's symbol and its addend name a fragment of a merged section, at the address `w`. -/
structure Merged (M : Bool) (look : Lookups L) (l l' : L) (S : Section (σ := σ)) (r : bald_elf_abi.Rela) (t n : Std.U32)
    (k : Std.Usize) (w : Std.U64) : Prop extends Record S r t n k where
  kind : t ≠ bald_elf_types.R_X86_64_NONE
  count : n.val < S.values.val.length
  live : S.debug = none ∨ ∃ g, S.debug = some g ∧
    bald_output_debug_relocs.Tombstones.value g S.obj S.layout S.resolution S.job (UScalar.cast .Usize n) = ok none
  /-- The symbol was resolved before, or its flags name a merged section. -/
  known : look.merges l (UScalar.cast .Usize n) = ok true ∨ look.merges l (UScalar.cast .Usize n) = ok false ∧
    ∃ x, bald_output_apply_merge.symbol_value M S.obj S.values S.symbol_flags n = ok (.Ok (x, true))
  found : look.merged l (UScalar.cast .Usize n) r.r_addend = ok (.Ok w, l')
  unedited : r.r_offset.val < S.first_edit.val ∨ Unedited S r

variable {S : Section (σ := σ)} {r : bald_elf_abi.Rela} {t n : Std.U32} {k : Std.Usize} {w : Std.U64} {s : Slice Std.U8}
  {M : Bool} {look : Lookups L} {l l' : L}

theorem general_merged (D I d : Bool) (p : Merged M look l l' S r t n k w) (room : k.val ≤ s.val.length) {u : Slice Std.U8}
    {q : core.result.Result Bool anyhow.Error} (put : row.Section.merged M I S s r k n w = ok (q, u)) :
    row.Section.general M D I look S l d s r = ok (q, l', d, u) := by
  have x : ¬ k > Slice.len s := by simp [UScalar.lt_equiv]; omega
  have y : ¬ (UScalar.cast .Usize n : Std.Usize) ≥ Slice.len S.values := by have := p.count; simp [UScalar.le_equiv]; omega
  have dead : row.Section.dead S n = ok none := by
    rcases p.live with h | ⟨g, h, none_⟩
    · simp only [row.Section.dead, h]
    · simp only [row.Section.dead, h, none_, bald_input_types.SymbolId.index, bind_ok, bind_tc_ok]
  rcases p.known with own | ⟨own, z, get⟩
  · simp only [row.Section.general, lift, p.offset, x, p.type, p.kind, p.symbol, bald_input_types.SymbolId.from_u32,
      bald_input_types.SymbolId.index, y, dead, uncurry, core.result.Result.Insts.CoreOpsTry.branch, own, p.found, put,
      bind_ok, bind_tc_ok, ite_true, ite_false, Bool.false_eq_true]
  · simp only [row.Section.general, lift, p.offset, x, p.type, p.kind, p.symbol, bald_input_types.SymbolId.from_u32,
      bald_input_types.SymbolId.index, y, dead, uncurry, core.result.Result.Insts.CoreOpsTry.branch, own, get, p.found, put,
      bind_ok, bind_tc_ok, ite_true, ite_false, Bool.false_eq_true]

/-- The field holds the fragment's address, or its distance. The addend is
part of the address, so the reference's formula gets none. -/
theorem merged_written (I : Bool) (rec : Record S r t n k) (m : SystemLink.Meaning) (field old : Nat) {rule : SystemLink.Rule}
    (known : SystemLink.X86.rule t.val = some rule) (finds : Finds s (input S r t n k (UScalar.hcast .I64 w) 0#i64) m t.val)
    (place : At (input S r t n k (UScalar.hcast .I64 w) 0#i64).place field)
    (holds : rule.holds (SystemLink.reduce rule.fit (rule.value.compute m 0 field)) = true)
    (small : old < 2 ^ (8 * rule.width)) (big : Roomy s) (room : k.val + rule.width ≤ s.val.length) :
    Wrote (row.Section.merged M I S s r k n w) s k.val false (stored rule m 0 field old) := by
  have usual : Wrote (row.Section.store M I S s r k n ⟨UScalar.hcast .I64 w, 0#i64⟩) s k.val false (stored rule m 0 field old) :=
    store_written (a := 0#i64) M I rec m field old known finds place holds small big room
  cases M with
  | false => simpa only [row.Section.merged, lift, bind_ok, bind_tc_ok, ite_false, Bool.false_eq_true] using usual
  | true =>
    by_cases word : t = bald_elf_types.R_X86_64_32
    case neg =>
      have h : (t != bald_elf_types.R_X86_64_32) = true := by simpa using word
      simpa only [row.Section.merged, rec.type, h, lift, bind_ok, bind_tc_ok, ite_true] using usual
    have h : (t != bald_elf_types.R_X86_64_32) = false := by simp [word]
    have c : t.val = 10 := by rw [word]; simp [bald_elf_types.R_X86_64_32]
    rw [c] at known finds
    cases known
    have is : Is (UScalar.hcast .I64 w) ((m.symbol : Int) + 0) := (show Is _ _ from finds.2).eq (by simp)
    have low : w.val ≤ (UScalar.cast .U64 core.num.U32.MAX : Std.U64).val := by
      have e : (w.val : Int) = SystemLink.reduce .unsigned ((m.symbol : Int) + 0) := by
        have same : (BitVec.ofInt 64 w.val) = BitVec.ofInt 64 ((m.symbol : Int) + 0) := (Is.unsigned w).symm.trans is
        have := congrArg BitVec.toNat same
        have top := w.hBounds
        simp only [BitVec.toNat_ofInt] at this
        simp only [SystemLink.reduce]
        simp at top
        omega
      have b : SystemLink.reduce .unsigned ((m.symbol : Int) + 0) < 2 ^ 32 := by
        simp only [SystemLink.Rule.holds, SystemLink.Rule.whole, SystemLink.Value.compute, CoreLink.Patch.Fit.within, Bool.and_eq_true,
          decide_eq_true_eq] at holds
        norm_num at holds ⊢; omega
      rw [show (UScalar.cast .U64 core.num.U32.MAX : Std.U64).val = 2 ^ 32 - 1 by simp [core.num.U32.MAX, U32.max, U32.rMax]]
      omega
    have in_ : ¬ w > UScalar.cast .U64 core.num.U32.MAX := by simp only [gt_iff_lt, UScalar.lt_equiv]; omega
    have room : k.val + 4 ≤ s.val.length := room
    obtain ⟨u, put, at_⟩ := write32 s k (UScalar.cast .U32 w) room
    refine ⟨u, ?_, ?_⟩
    · simp only [row.Section.merged, rec.type, h, fits_at (w := 4#usize) room, in_, put, lift, bind_ok, bind_tc_ok, ite_true, ite_false, Bool.false_eq_true]
    · rw [at_, stored_whole _ 4 (by decide) _ _ _ _ _ small]
      have same : (UScalar.cast .U32 w : Std.U32) = IScalar.hcast .U32 (UScalar.hcast .I64 w : Std.I64) := by
        apply (UScalar.eq_equiv_bv_eq _ _).mpr
        change w.bv.setWidth 32 = (w.bv.setWidth 64).signExtend 32
        rw [BitVec.setWidth_eq]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_signExtend]
      rw [same, is.word32]; rfl

/-- A relocation of bytes that relaxation deleted does nothing. -/
theorem row_erased (D I d : Bool) {x : bald_layout_placement.SectionDels (σ := σ)} (late : S.first_edit.val ≤ r.r_offset.val)
    (has : S.deletions = some x) (gone : bald_layout_placement.SectionDels.erased x r.r_offset = ok true) :
    row.Section.row M D I look S l d s r = ok (.Ok false, l, d, s) := by
  have h : ¬ r.r_offset < S.first_edit := by simp [UScalar.lt_equiv]; omega
  simp only [row.Section.row, h, row.Section.edit, has, gone, uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok, ite_true, ite_false]

theorem set_some {α : Type} (l : List α) (i : Nat) (x : α) : l.set_opt i (some x) = l.set i x := by
  induction l generalizing i with
  | nil => simp
  | cons y l ih =>
    cases i with
    | zero => simp
    | succ i => rw [List.set_opt_cons_nzero' _ _ _ _ (by omega)]; simp [ih]

/-- A block that lost its trailing jump and now branches to that jump's target
otherwise. The branch in front of the field gets the opposite condition, whose
opcode differs in the lowest bit. The field is then one of a relocation against
the new target. -/
theorem row_flipped (D I d : Bool) {f : bald_layout_types.X86JumpFlip} (late : S.first_edit.val ≤ r.r_offset.val)
    (kept : S.deletions = none ∨ ∃ x, S.deletions = some x ∧ bald_layout_placement.SectionDels.erased x r.r_offset = ok false)
    (flip : S.jump_flip = some f) (here : f.offset = r.r_offset) {at_ : Nat} (field : (UScalar.cast .Usize r.r_offset : Std.Usize).val = at_ + 1)
    (room : at_ < s.val.length) :
    ∃ u : Slice Std.U8, u.val = s.val.set at_ (s.val[at_] ^^^ 1#u8) ∧
      row.Section.row M D I look S l d s r =
        row.Section.general M D I look S l d u { r with r_info := f.target_info, r_addend := f.target_addend } := by
  have h : ¬ r.r_offset < S.first_edit := by simp [UScalar.lt_equiv]; omega
  obtain ⟨o, sub, is⟩ : ∃ o, Std.Usize.checked_sub (UScalar.cast .Usize r.r_offset) 1#usize = some o ∧ o.val = at_ := by
    have spec := Std.Usize.checked_sub_bv_spec (UScalar.cast .Usize r.r_offset) 1#usize
    cases e : Std.Usize.checked_sub (UScalar.cast .Usize r.r_offset) 1#usize with
    | none => rw [e] at spec; simp only at spec; have : (1#usize : Std.Usize).val = 1 := rfl; omega
    | some o =>
      rw [e] at spec; simp only at spec
      have : (1#usize : Std.Usize).val = 1 := rfl
      exact ⟨o, rfl, by omega⟩
  subst is
  have turned : ∃ u : Slice Std.U8, u.val = s.val.set o.val (s.val[o.val] ^^^ 1#u8) ∧ row.invert s r.r_offset = ok (.Ok (), u) := by
    refine ⟨s.set_opt o (some (s.val[o.val] ^^^ 1#u8)), by rw [Slice.set_opt_val_eq, set_some], ?_⟩
    simp [row.invert, sub, lift, core.slice.Slice.get_mut, List.getElem?_eq_getElem room]
  obtain ⟨u, is, run⟩ := turned
  refine ⟨u, is, ?_⟩
  have edit : row.Section.edit S s r.r_offset = ok (.Ok (.Flipped f.target_info f.target_addend), u) := by
    rcases kept with g | ⟨x, g, stays⟩
    · simp only [row.Section.edit, g, flip, here, run, uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok, ite_true]
    · simp only [row.Section.edit, g, stays, flip, here, run, uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok, ite_true,
        ite_false, Bool.false_eq_true]
  simp only [row.Section.row, h, edit, uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok, ite_false]

/-- What `apply` does for a relocation without a short path is what the row does with its operands. -/
theorem store_applied (M I : Bool) {v a : Std.I64} (rec : Record S r t n k)
    (code : t ≠ bald_elf_types.R_X86_64_64 ∧ t ≠ bald_elf_types.R_X86_64_PC32 ∧ t ≠ bald_elf_types.R_X86_64_PLT32) {u : Slice Std.U8}
    {q : core.result.Result Bool anyhow.Error} (run : apply I s (input S r t n k v a) = ok (q, u)) :
    row.Section.store M I S s r k n ⟨v, a⟩ = ok (q, u) := by
  have b : scalar.handles t v (core.option.Option.is_some S.branch_routes) = ok false := by
    obtain ⟨b, short, codes⟩ := handled t v (core.option.Option.is_some S.branch_routes)
    cases b with
    | false => exact short
    | true => rcases codes rfl with h | h; exacts [absurd h code.2.1, absurd h.1 code.2.2]
  have full : row.Section.store false I S s r k n ⟨v, a⟩ = ok (q, u) := by
    simp only [input] at run
    simp only [row.Section.store, rec.type, b, run, bald_input_types.SymbolId.index, lift, bind_ok, bind_tc_ok, ite_false, Bool.false_eq_true, ite_self]
  cases M with
  | false => exact full
  | true =>
    rw [← full]
    simp only [row.Section.store, rec.type, code.1, lift, bind_ok, bind_tc_ok, ite_true, ite_false, Bool.false_eq_true]

/-- Whatever the dispatcher does to an instruction that it rewrites, the loop
does, and then skips as many records as it says. -/
theorem row_applied (D I d : Bool) {v a : Std.I64} (p : Plain M look l S r t n k v a) (room : k.val ≤ s.val.length)
    (code : t ≠ bald_elf_types.R_X86_64_64 ∧ t ≠ bald_elf_types.R_X86_64_PC32 ∧ t ≠ bald_elf_types.R_X86_64_PLT32) {u : Slice Std.U8}
    {q : core.result.Result Bool anyhow.Error} (run : apply I s (input S r t n k v a) = ok (q, u)) :
    row.Section.row M D I look S l d s r = ok (q, l, d, u) := by
  exact row_plain D I d p room (store_applied M I p.toRecord code run)

#print axioms general_merged
#print axioms merged_written
#print axioms row_erased
#print axioms row_flipped
#print axioms row_applied

end Apply
