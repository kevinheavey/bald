import ApplySection
import ApplyRefuse

/-! The loop succeeds exactly when every field of the section can hold its value. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
open LinkBytes
set_option linter.unusedSimpArgs false

namespace Apply
variable {σ : Type} [Foreign σ] [ForeignCalls σ] {L : Type}
variable {S : Section (σ := σ)} {r : bald_elf_abi.Rela} {t n : Std.U32} {k : Std.Usize} {v a : Std.I64} {s : Slice Std.U8}

/-- The short path of a call or a PC-relative field refuses it too. -/
theorem short_refused (speaks : Speaks σ) (rec : Record S r t n k) (alone : S.shared_dyn = none)
    (takes : scalar.handles t v (core.option.Option.is_some S.branch_routes) = ok true) (big : Roomy s) (room : k.val + 4 ≤ s.val.length)
    (far : ¬ Small 32 (core.num.I64.wrapping_sub (core.num.I64.wrapping_add v a) (input S r t n k v a).place).val) :
    Refused (row.Section.store false false S s r k n ⟨v, a⟩) := by
  unfold Roomy at big
  obtain ⟨m, add, wrap, is⟩ := Straight.plusSize k 4#usize (by simp; omega)
  have x : ¬ k > Slice.len s := by simp [UScalar.lt_equiv]; omega
  have y : ¬ m > Slice.len s := by simp [UScalar.lt_equiv] at is ⊢; omega
  obtain ⟨e, tells⟩ := speaks.short S.obj t (UScalar.cast .Usize n) (toStr "out of range (target too far)")
  refine ⟨e, s, ?_⟩
  simp only [input] at far
  unfold row.Section.store
  stops [rec.type, alone, core.option.Option.is_none, Option.isNone_none, takes, scalar.write, x, y, add, wrap, pc32_none _ _ _ far,
    row.Section.too_far, row.Section.error, bald_input_types.SymbolId.index, tells, uncurry]

/-- No way to store a field takes a value that does not fit. -/
theorem store_refused (M : Bool) (speaks : Speaks σ) (rec : Record S r t n k) (m : SystemLink.Meaning) (field : Nat) {rule : SystemLink.Rule}
    (code : t.val ∈ staticCodes) (known : SystemLink.X86.rule t.val = some rule) (finds : Finds s (input S r t n k v a) m t.val)
    (place : At (input S r t n k v a).place field) (strict : Strict S.layout.lld t.val m a.val)
    (over : rule.holds (SystemLink.reduce rule.fit (rule.value.compute m a.val field)) = false)
    (big : Roomy s) (room : k.val + rule.width ≤ s.val.length) : Refused (row.Section.store M false S s r k n ⟨v, a⟩) := by
  have word : t ≠ bald_elf_types.R_X86_64_64 := by
    intro h
    have c : t.val = 1 := by rw [h]; simp [bald_elf_types.R_X86_64_64]
    rw [c] at known
    cases known
    simp [SystemLink.Rule.holds, SystemLink.Rule.whole, CoreLink.Patch.Fit.within, Int.emod_one] at over
  have usual : Refused (row.Section.store false false S s r k n ⟨v, a⟩) := by
    by_cases short : S.shared_dyn = none ∧ scalar.handles t v (core.option.Option.is_some S.branch_routes) = ok true
    · obtain ⟨alone, takes⟩ := short
      obtain ⟨_, takes', codes⟩ := handled t v (core.option.Option.is_some S.branch_routes)
      rw [takes] at takes'
      obtain rfl := (Result.ok.injEq .. ▸ takes' : true = _)
      have plain (x : Nat) (at_ : At v x) (is : rule = SystemLink.Rule.whole rule.value 4 .signed)
          (value : rule.value.compute m a.val field = (x : Int) + a.val - field) :
          Refused (row.Section.store false false S s r k n ⟨v, a⟩) := by
        refine short_refused speaks rec alone takes big (by rw [is] at room; exact room) ?_
        rw [((at_.add (Is.self a)).sub place).val]
        rw [value, is] at over
        simp only [SystemLink.Rule.holds, SystemLink.Rule.whole, Nat.cast_one, Int.emod_one, beq_self_eq_true, Bool.and_true] at over
        exact small_not (by decide) over
      rcases codes rfl with pc | ⟨plt, nonzero⟩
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
    · have full := refused speaks s (input S r t n k v a) m field code known finds place strict over big room
      have same : row.Section.store false false S s r k n ⟨v, a⟩ = apply false s (input S r t n k v a) := by
        unfold row.Section.store
        obtain ⟨b, takes, _⟩ := handled t v (core.option.Option.is_some S.branch_routes)
        simp only [rec.type, bald_input_types.SymbolId.index, lift, bind_ok, bind_tc_ok, ite_false, Bool.false_eq_true, takes, input]
        cases alone : S.shared_dyn with
        | none =>
          cases b with
          | true => exact absurd ⟨alone, takes⟩ short
          | false => simp only [core.option.Option.is_none, Option.isNone_none, ite_true, ite_false, bind_ok, Bool.false_eq_true]
        | some _ => simp only [core.option.Option.is_none, Option.isNone_some, ite_false, Bool.false_eq_true]
      rw [same]; exact full
  cases M with
  | false => exact usual
  | true => rw [store_same false rec word]; exact usual

/-- Nor does the address of a fragment. -/
theorem merged_refused (M : Bool) {w : Std.U64} (speaks : Speaks σ) (rec : Record S r t n k) (m : SystemLink.Meaning) (field : Nat) {rule : SystemLink.Rule}
    (code : t.val ∈ staticCodes) (known : SystemLink.X86.rule t.val = some rule)
    (finds : Finds s (input S r t n k (UScalar.hcast .I64 w) 0#i64) m t.val)
    (place : At (input S r t n k (UScalar.hcast .I64 w) 0#i64).place field) (strict : Strict S.layout.lld t.val m 0)
    (over : rule.holds (SystemLink.reduce rule.fit (rule.value.compute m 0 field)) = false)
    (big : Roomy s) (room : k.val + rule.width ≤ s.val.length) : Refused (row.Section.merged M false S s r k n w) := by
  have usual : Refused (row.Section.store M false S s r k n ⟨UScalar.hcast .I64 w, 0#i64⟩) :=
    store_refused (a := 0#i64) M speaks rec m field code known finds place strict over big room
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
    have high : w > UScalar.cast .U64 core.num.U32.MAX := by
      have e : (w.val : Int) = SystemLink.reduce .unsigned ((m.symbol : Int) + 0) := by
        have same : (BitVec.ofInt 64 w.val) = BitVec.ofInt 64 ((m.symbol : Int) + 0) := (Is.unsigned w).symm.trans is
        have := congrArg BitVec.toNat same
        have top := w.hBounds
        simp only [BitVec.toNat_ofInt] at this
        simp only [SystemLink.reduce]
        simp at top
        omega
      simp only [SystemLink.Rule.holds, SystemLink.Rule.whole, SystemLink.Value.compute, CoreLink.Patch.Fit.within, Nat.cast_one, Int.emod_one,
        beq_self_eq_true, Bool.and_true, decide_eq_false_iff_not, ← e] at over
      rw [gt_iff_lt, UScalar.lt_equiv, show (UScalar.cast .U64 core.num.U32.MAX : Std.U64).val = 2 ^ 32 - 1 by simp [core.num.U32.MAX, U32.max, U32.rMax]]
      norm_num at over ⊢; omega
    have room : k.val + 4 ≤ s.val.length := room
    obtain ⟨x, tells⟩ := speaks.located S.obj t (UScalar.cast .Usize n) (UScalar.cast .Usize S.job.section.section) r.r_offset
      (toStr "out of range for R_X86_64_32")
    exact ⟨x, s, by stops [row.Section.merged, rec.type, h, fits_at (w := 4#usize) room, high, bald_input_types.SymbolId.index,
      bald_input_types.InputSectionId.impl.section, bald_input_types.SectionId.index, bald_output_apply_x86_64_errors.range_error, tells, uncurry]⟩

variable {M : Bool} {look : Lookups L} {size : Nat}

/-- A relocation of a static executable, in a mode where Bald and the reference agree on the values that fit. -/
structure Checked (S : Section (σ := σ)) (x : Known) : Prop where
  code : x.type.val ∈ staticCodes
  strict : Strict S.layout.lld x.type.val x.meaning x.addend.val

theorem known_refused (D d : Bool) (speaks : Speaks σ) (same : S.values.val.length = S.symbol_flags.val.length) {x : Known} {l l1 : L}
    (a : Agrees S s.val.length x) (c : Checked S x) (reads : Reads M look S x l l1) (over : x.rule.holds x.field.value = false) (big : Roomy s) :
    row.Section.direct S s x.rela = ok (false, s) ∧ ∃ e u, row.Section.row M D false look S l d s x.rela = ok (.Err e, l1, d, u) := by
  have room := a.room
  have code := c.code
  have strict := c.strict
  -- A successful direct write establishes the reference range check too.
  have slow {v : Std.I64} (rec : Record S x.rela x.type x.symbol x.offset) (address : DirectAddress S x.symbol v)
      (addend : row.Section.moved_addend S x.rela x.offset x.symbol = ok x.addend)
      (finds : Finds s (input S x.rela x.type x.symbol x.offset v x.addend) x.meaning x.type.val) :
      row.Section.direct S s x.rela = ok (false, s) := by
    rcases direct_field (s := s) rec same address addend with h | ⟨u, _, direct⟩
    · exact h
    · have fit := (direct.agrees x.meaning x.address 0 a.rule finds (by exact Nat.two_pow_pos _)).2
      have valid : x.rule.holds x.field.value = true := fit
      exact absurd valid (by simp [over])
  cases reads with
  | plain p =>
    obtain ⟨e, u, put⟩ := store_refused M speaks p.toRecord x.meaning x.address code a.rule (a.finds s) a.place strict over big room
    exact ⟨slow p.toRecord p.address p.addend (a.finds s), e, u, row_plain D false d p (by omega) put⟩
  | absent p zero =>
    have finds := a.finds s
    have place := a.place
    rw [zero] at finds place
    obtain ⟨e, u, put⟩ := store_refused M speaks p.toRecord x.meaning x.address code a.rule finds place strict over big room
    exact ⟨slow p.toRecord p.address p.addend finds, e, u, row_kept D false d p.unedited (general_absent D false d p (by omega) put)⟩
  | @merged _ w p value none_ flag =>
    have finds := a.finds s
    have place := a.place
    simp only [Known.field] at over
    rw [value, none_] at finds place
    rw [none_] at over strict
    obtain ⟨e, u, put⟩ := merged_refused M speaks p.toRecord x.meaning x.address code a.rule finds place strict over big room
    exact ⟨slow_special p.toRecord same flag, e, u, row_kept D false d p.unedited (general_merged D false d p (by omega) put)⟩

/-- The loop stops with an error at the first value that does not fit. -/
theorem loop_refused (D : Bool) (speaks : Speaks σ) (same : S.values.val.length = S.symbol_flags.val.length) (relas : bald_reloc_records.Relocations)
    (stop : Std.Usize) {rs : List bald_elf_abi.Rela} {xs : List Known} {l l' : L} (all : Follows M look S size rs xs l l')
    (checked : ∀ x ∈ xs, Checked S x) (over : ∃ x ∈ xs, x.rule.holds x.field.value = false) (first : Std.Usize) (s : Slice Std.U8) (d : Bool)
    (count : first.val + rs.length = stop.val)
    (read : ∀ j (h : j < rs.length) (i : Std.Usize), i.val = first.val + j → bald_reloc_records.Relocations.at relas i = ok rs[j])
    (long : s.val.length = size) (big : Roomy s) :
    ∃ e l1 u, run_loop M D false look S S.base S.shared_dyn S.branch_routes S.weak_calls S.unallocated S.tombstone S.tls_offsets S.debug S.dtp
      S.deletions S.jump_flip S.first_edit S.direct_words l s relas stop d first = ok (.Err e, l1, u) := by
  -- One turn, and then the rest of the loop.
  have go {i j : Std.Usize} {l l1 : L} {s s1 : Slice Std.U8} {ps : Pieces} (h : i.val < stop.val)
      (one : Turn M D false look S relas i j l l1 d d s s1 ps)
      (rest : ∃ e l2 u, run_loop M D false look S S.base S.shared_dyn S.branch_routes S.weak_calls S.unallocated S.tombstone S.tls_offsets S.debug S.dtp
        S.deletions S.jump_flip S.first_edit S.direct_words l1 s1 relas stop d j = ok (.Err e, l2, u)) :
      ∃ e l2 u, run_loop M D false look S S.base S.shared_dyn S.branch_routes S.weak_calls S.unallocated S.tombstone S.tls_offsets S.debug S.dtp
        S.deletions S.jump_flip S.first_edit S.direct_words l s relas stop d i = ok (.Err e, l2, u) := by
    obtain ⟨e, l2, u, rest⟩ := rest
    refine ⟨e, l2, u, ?_⟩
    rw [run_loop, loop.eq_def]
    simp only [one.body h, bind_ok, bind_tc_ok]
    exact rest
  induction all generalizing first s with
  | nil => simp at over
  | @skip r rs xs l l' quiet _ ih =>
    simp only [List.length_cons] at count
    have top : stop.val ≤ Std.Usize.max := by scalar_tac
    obtain ⟨m, _, _, next⟩ := Straight.plusSize first 1#usize (by simp; omega)
    have next : m.val = first.val + 1 := next
    obtain ⟨slow, way⟩ := row_quiet (M := M) (look := look) (l := l) D false d (long ▸ quiet)
    exact go (by omega) ⟨r, read 0 (by simp) first (by simp), Stores.none s, .inr ⟨false, slow, way, by simpa using next⟩⟩
      (ih checked over m s (by omega) (fun j h i at_ => by have := read (j + 1) (by simp; omega) i (by omega); simpa using this) long big)
  | @cons x rs xs l l1 l' a reads _ ih =>
    subst long
    have room := a.room
    simp only [List.length_cons] at count
    have top : stop.val ≤ Std.Usize.max := by scalar_tac
    obtain ⟨m, add, wrap, next⟩ := Straight.plusSize first 1#usize (by simp; omega)
    have next : m.val = first.val + 1 := next
    have here : bald_reloc_records.Relocations.at relas first = ok x.rela := read 0 (by simp) first (by simp)
    cases fits : x.rule.holds x.field.value with
    | false =>
      obtain ⟨slow, e, u, bad⟩ := known_refused (M := M) (look := look) D d speaks same a (checked x (by simp)) reads fits big
      have h : first < stop := by simp [UScalar.lt_equiv]; omega
      refine ⟨e, l1, u, ?_⟩
      rw [run_loop, loop.eq_def]
      stops [run_loop.body, h, here, add, wrap, slow, bad, uncurry]
    | true =>
      obtain ⟨u, is, way⟩ := known_step D false d same a reads fits big
      have len : u.val.length = s.val.length := by rw [is, List.length_setSlice!]
      have st : Stores s [(x.offset.val, _)] u := Stores.one (by rw [stored_length]; exact room) is
      have over : ∃ y ∈ xs, y.rule.holds y.field.value = false := by
        obtain ⟨y, my, bad⟩ := over
        rcases List.mem_cons.mp my with rfl | my
        · rw [fits] at bad; cases bad
        · exact ⟨y, my, bad⟩
      refine go (by omega) ⟨x.rela, here, st, ?_⟩ (ih (fun y my => checked y (List.mem_cons_of_mem _ my)) over m u (by omega)
        (fun j h i at_ => by have := read (j + 1) (by simp; omega) i (by omega); simpa using this) len (by unfold Roomy at big ⊢; rw [len]; exact big))
      rcases way with ⟨h, k⟩ | ⟨h, g⟩
      · exact .inl ⟨h, next, k, rfl⟩
      · exact .inr ⟨false, h, g, by simpa using next⟩

/-- The loop returns without an error if and only if every field of the plan can hold its value. Then it stored them
as the reference does. The two parts of `ApplyClaim` need one direction each. -/
theorem section_decided (D : Bool) (speaks : Speaks σ) (same : S.values.val.length = S.symbol_flags.val.length) (relas : bald_reloc_records.Relocations)
    (first stop : Std.Usize) {rs : List bald_elf_abi.Rela} {xs : List Known} {l l' : L} (s : Slice Std.U8)
    (all : Follows M look S s.val.length rs xs l l') (checked : ∀ x ∈ xs, Checked S x)
    (count : first.val + rs.length = stop.val)
    (read : ∀ j (h : j < rs.length) (i : Std.Usize), i.val = first.val + j → bald_reloc_records.Relocations.at relas i = ok rs[j])
    (big : Roomy s) (start : Nat) {fs : List LinkLayout.Field} (plan : List.Forall₂ (Planned start) xs fs) :
    (∃ b l1 u, run M D false look S l s relas first stop = ok (.Ok b, l1, u)) ↔ ∀ f ∈ fs, (fieldOf start f).rule.holds (fieldOf start f).value = true := by
  constructor
  · rintro ⟨b, l1, u, ran⟩
    rw [planned_fit all.agree plan]
    intro x mx
    by_contra bad
    obtain ⟨e, l2, u', stops⟩ := loop_refused D speaks same relas stop all checked ⟨x, mx, by simpa using bad⟩ first s false count read rfl big
    exact absurd (ran.symm.trans stops) (by simp)
  · intro fit
    obtain ⟨u, runs, _⟩ := section_planned D false same relas first stop s all count read big start plan fit
    exact ⟨_, _, u, runs⟩

#print axioms short_refused
#print axioms section_decided

end Apply
