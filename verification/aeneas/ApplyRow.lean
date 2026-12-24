import ApplyStatic

/-! One relocation of a section, from its record to its field. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
set_option linter.unusedSimpArgs false

namespace Apply
variable {σ : Type} [Foreign σ] [ForeignCalls σ]

/-- The record's type, its symbol, and the offset of its field in the output slice. -/
structure Record (S : Section (σ := σ)) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) : Prop where
  type : bald_elf_abi.Rela.rtype r = ok t
  symbol : bald_elf_abi.Rela.sym r = ok n
  offset : core.num.Usize.wrapping_sub (UScalar.cast .Usize r.r_offset) S.base = k

/-- What the dispatcher gets for a record. -/
def input (S : Section (σ := σ)) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (v a : Std.I64) : ApplyInput (σ := σ) where
  job := S.job
  obj := S.obj
  resolution := S.resolution
  layout := S.layout
  src := S.src
  rela := r
  shared_dyn := S.shared_dyn
  branch_routes := S.branch_routes
  off := k
  rtype := t
  sym_idx := UScalar.cast .Usize n
  symbol := v
  addend := a
  place := UScalar.hcast .I64 (core.num.U64.wrapping_add S.job.addr (UScalar.cast .U64 (core.num.Usize.wrapping_add k S.base)))
  thread_pointer := UScalar.hcast .I64 S.layout.tp_addr
  dynamic_thread_pointer := UScalar.hcast .I64 S.layout.tls_vaddr

variable {S : Section (σ := σ)} {r : bald_elf_abi.Rela} {t n : Std.U32} {k : Std.Usize} {v a : Std.I64} {s : Slice Std.U8}

/-- Without a loader and with a direct target, a branch goes to the symbol. -/
theorem branch_direct {i : ApplyInput (σ := σ)} {w : Std.I64} (alone : i.shared_dyn = none)
    (known : i.symbol ≠ 0#i64 ∨ i.rtype ≠ bald_elf_types.R_X86_64_PLT32) (found : basic.branch_target i = ok w) : w = i.symbol := by
  have same (x : Std.I64) : ApplyInput.preemptible_plt_target i x = ok x := by simp only [ApplyInput.preemptible_plt_target, alone]
  unfold basic.branch_target at found
  split at found
  · rw [same] at found; simpa using found.symm
  · rename_i zero
    split at found
    · rw [same] at found; simpa using found.symm
    · rename_i plt
      simp only [bne_iff_ne, ne_eq, not_not] at zero plt
      rcases known with h | h
      · exact absurd zero h
      · exact absurd plt h

/-- The short path of an ordinary call or PC-relative field. -/
theorem scalar_write {p : Std.I64} (big : Roomy s) (room : k.val + 4 ≤ s.val.length)
    (reach : Small 32 (core.num.I64.wrapping_sub (core.num.I64.wrapping_add v a) p).val) :
    ∃ d, scalar.write s k v a p = ok (.Ok (), d) ∧
      d.val = s.val.setSlice! k.val (little 4 (IScalar.hcast .U32 (core.num.I64.wrapping_sub (core.num.I64.wrapping_add v a) p) : Std.U32).val) := by
  unfold Roomy at big
  obtain ⟨m, add, wrap, is⟩ := Straight.plusSize k 4#usize (by simp; omega)
  have x : ¬ k > Slice.len s := by simp [UScalar.lt_equiv]; omega
  have y : ¬ m > Slice.len s := by simp [UScalar.lt_equiv] at is ⊢; omega
  obtain ⟨d, put, is⟩ := write32 s k (IScalar.hcast .U32 (core.num.I64.wrapping_sub (core.num.I64.wrapping_add v a) p)) room
  exact ⟨d, by simp only [scalar.write, x, y, add, wrap, lift, pc32_value _ _ _ reach, put, bind_ok, bind_tc_ok, ite_false], is⟩

theorem fits_any (w : Std.Usize) : row.fits s k w = ok (decide (k.val + w.val ≤ s.val.length)) := by
  have spec := Std.Usize.checked_add_bv_spec k w
  have top : s.val.length ≤ Std.Usize.max := s.property
  unfold row.fits
  cases sum : Std.Usize.checked_add k w with
  | none =>
    rw [sum] at spec
    have out : ¬ k.val + w.val ≤ s.val.length := by simp only at spec; omega
    simp only [lift, sum, bind_ok, bind_tc_ok, out, decide_false]
  | some m =>
    rw [sum] at spec
    have is : m.val = k.val + w.val := spec.2.1
    have e : (m ≤ Slice.len s) = (k.val + w.val ≤ s.val.length) := by simp [UScalar.le_equiv, is]
    simp only [lift, sum, bind_ok, bind_tc_ok, e]

theorem fits_at {w : Std.Usize} (room : k.val + w.val ≤ s.val.length) : row.fits s k w = ok true := by
  rw [fits_any, decide_eq_true room]

/-- Only the absolute word has a path of its own in a debug section. -/
theorem store_same (I : Bool) (rec : Record S r t n k) (other : t ≠ bald_elf_types.R_X86_64_64) :
    row.Section.store true I S s r k n ⟨v, a⟩ = row.Section.store false I S s r k n ⟨v, a⟩ := by
  unfold row.Section.store
  simp only [rec.type, bind_ok, bind_tc_ok, other, ite_true, ite_false, Bool.false_eq_true]

omit [Foreign σ] [ForeignCalls σ] in
theorem handled (t : Std.U32) (v : Std.I64) (routed : Bool) : ∃ b, scalar.handles t v routed = ok b ∧
    (b = true → t = bald_elf_types.R_X86_64_PC32 ∨ t = bald_elf_types.R_X86_64_PLT32 ∧ v ≠ 0#i64) := by
  unfold scalar.handles
  split
  · exact ⟨true, rfl, fun _ => .inl (by assumption)⟩
  · split
    · split
      · rename_i plt nonzero
        exact ⟨_, rfl, fun _ => .inr ⟨plt, by simpa using nonzero⟩⟩
      · exact ⟨false, rfl, by simp⟩
    · exact ⟨false, rfl, by simp⟩

/-- The record goes to the dispatcher, or takes the short path. -/
theorem store_paths (I : Bool) (rec : Record S r t n k) (big : Roomy s) :
    row.Section.store false I S s r k n ⟨v, a⟩ = apply I s (input S r t n k v a) ∨
    ((t = bald_elf_types.R_X86_64_PC32 ∨ t = bald_elf_types.R_X86_64_PLT32 ∧ v ≠ 0#i64) ∧ S.shared_dyn = none ∧
      (k.val + 4 ≤ s.val.length → Small 32 (core.num.I64.wrapping_sub (core.num.I64.wrapping_add v a) (input S r t n k v a).place).val →
        Wrote (row.Section.store false I S s r k n ⟨v, a⟩) s k.val false
          (little 4 (IScalar.hcast .U32 (core.num.I64.wrapping_sub (core.num.I64.wrapping_add v a) (input S r t n k v a).place) : Std.U32).val))) := by
  unfold row.Section.store
  simp only [rec.type, bald_input_types.SymbolId.index, lift, bind_ok, bind_tc_ok, ite_false, Bool.false_eq_true]
  by_cases alone : S.shared_dyn = none
  · obtain ⟨b, short, codes⟩ := handled t v (core.option.Option.is_some S.branch_routes)
    simp only [alone, short, core.option.Option.is_none, Option.isNone_none, ite_true, bind_ok]
    cases b with
    | false => left; simp only [Bool.false_eq_true, ite_false, input, alone]
    | true =>
      refine .inr ⟨codes rfl, trivial, fun room reach => ?_⟩
      obtain ⟨d, run, is⟩ := scalar_write big room reach
      refine ⟨d, ?_, is⟩
      simp only [input] at run
      simp only [ite_true, run, bind_ok]
      rfl
  · left
    have one : S.shared_dyn.isNone = false := by cases h : S.shared_dyn <;> simp_all
    simp only [core.option.Option.is_none, one, Bool.false_eq_true, ite_false, input]

/-- Every way to store a record's field gives the reference's bytes. -/
theorem store_written (M I : Bool) (rec : Record S r t n k) (m : SystemLink.Meaning) (field old : Nat) {rule : SystemLink.Rule}
    (known : SystemLink.X86.rule t.val = some rule) (finds : Finds s (input S r t n k v a) m t.val)
    (place : At (input S r t n k v a).place field)
    (holds : rule.holds (SystemLink.reduce rule.fit (rule.value.compute m a.val field)) = true)
    (small : old < 2 ^ (8 * rule.width)) (big : Roomy s) (room : k.val + rule.width ≤ s.val.length) :
    Wrote (row.Section.store M I S s r k n ⟨v, a⟩) s k.val false (stored rule m a.val field old) := by
  have full := written I s (input S r t n k v a) m field old known finds place holds small big room
  have usual : Wrote (row.Section.store false I S s r k n ⟨v, a⟩) s k.val false (stored rule m a.val field old) := by
    rcases store_paths (v := v) (a := a) (s := s) I rec big with same | ⟨codes, alone, short⟩
    · rw [same]; exact full
    · have plain (x : Nat) (at_ : At v x) (is : rule = SystemLink.Rule.whole rule.value 4 .signed)
          (value : rule.value.compute m a.val field = (x : Int) + a.val - field) :
          Wrote (row.Section.store false I S s r k n ⟨v, a⟩) s k.val false (stored rule m a.val field old) := by
        have w : rule.width = 4 := by rw [is]; rfl
        have total := (at_.add (Is.self a)).sub place
        have reach : Small 32 (SystemLink.reduce .signed ((x : Int) + a.val - field)) := by
          rw [value, is] at holds
          simp only [SystemLink.Rule.holds, SystemLink.Rule.whole, Bool.and_eq_true] at holds
          exact small_of (by decide) holds.1
        have go := short (by rw [w] at room; exact room) (by rw [total.val]; exact reach)
        rw [total.word32] at go
        rw [w] at small
        rw [is, stored_whole _ 4 (by decide) _ _ _ _ _ small, value]; exact go
      rcases codes with pc | ⟨plt, nonzero⟩
      · have c : t.val = 2 := by rw [pc]; simp [bald_elf_types.R_X86_64_PC32]
        rw [c] at known finds
        obtain ⟨w, _, found, _, at_⟩ := finds
        have e := branch_direct alone (.inr (by rw [show (input S r t n k v a).rtype = t from rfl, pc]; simp [bald_elf_types.R_X86_64_PC32, bald_elf_types.R_X86_64_PLT32])) found
        subst e
        cases known
        exact plain m.symbol at_ rfl rfl
      · have c : t.val = 4 := by rw [plt]; simp [bald_elf_types.R_X86_64_PLT32]
        rw [c] at known finds
        obtain ⟨w, _, found, _, at_⟩ := finds
        have e := branch_direct alone (.inl nonzero) found
        subst e
        cases known
        exact plain m.branch at_ rfl rfl
  cases M with
  | false => exact usual
  | true =>
    by_cases word : t = bald_elf_types.R_X86_64_64
    · have c : t.val = 1 := by rw [word]; simp [bald_elf_types.R_X86_64_64]
      rw [c] at known finds
      cases known
      obtain ⟨d, put, is⟩ := write64 s k (IScalar.hcast .U64 (core.num.I64.wrapping_add v a)) room
      refine ⟨d, ?_, ?_⟩
      · unfold row.Section.store
        simp only [rec.type, bind_ok, bind_tc_ok, word, ite_true, fits_at (w := 8#usize) room, lift, put]
      · rw [is, stored_whole _ 8 (by decide) _ _ _ _ _ small, (Is.add (v := v) finds.2 (Is.self a)).word64]; rfl
    · rw [store_same I rec word]; exact usual

#print axioms store_written

end Apply
