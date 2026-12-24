import ApplyDecide

/-! A use of `__tls_get_addr` that no relaxation removed stops the link, if no input defines the name.
Its symbol then has the flag `DEFERRED`. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
set_option linter.unusedSimpArgs false

namespace Apply
variable {σ : Type} [Foreign σ] [ForeignCalls σ] {L : Type}
variable {M : Bool} {look : Lookups L} {S : Section (σ := σ)} {r : bald_elf_abi.Rela} {t n : Std.U32} {k : Std.Usize} {size : Nat}

/-- A relocation in a loaded section against a symbol with the flag. -/
structure Deferred (look : Lookups L) (l : L) (S : Section (σ := σ)) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) : Prop
    extends Record S r t n k where
  kind : t ≠ bald_elf_types.R_X86_64_NONE
  count : n.val < S.values.val.length
  live : S.debug = none
  flag : ∃ f, S.symbol_flags.val[n.val]? = some f ∧ f &&& bald_input_types.symbol_flags.DEFERRED ≠ 0#u8
  /-- The cache of merged symbols does not know the symbol. -/
  own : look.merges l (UScalar.cast .Usize n) = ok false
  unedited : r.r_offset.val < S.first_edit.val ∨ Unedited S r

omit [ForeignCalls σ] in
/-- Such a symbol has no value. -/
theorem value_deferred (count : n.val < S.values.val.length) {f : Std.U8}
    (flag : S.symbol_flags.val[n.val]? = some f) (set_ : f &&& bald_input_types.symbol_flags.DEFERRED ≠ 0#u8) :
    ∃ e, bald_output_apply_merge.symbol_value M S.obj S.values S.symbol_flags n = ok (.Err e) := by
  have tell : bald_output_apply_merge.undefined S.obj n = ok () := rfl
  have b : Slice.index_usize S.symbol_flags (UScalar.cast .Usize n) = ok f := fetch _ _ _ (by rw [number]; exact flag)
  have a : Slice.index_usize S.values (UScalar.cast .Usize n) = ok S.values.val[n.val] := by
    simp [Slice.index_usize, number, List.getElem?_eq_getElem count]
  have c : (f &&& bald_input_types.symbol_flags.DEFERRED != 0#u8) = true := by simpa using set_
  refine ⟨(), ?_⟩
  cases M
  · simp only [bald_output_apply_merge.symbol_value, bald_input_types.SymbolId.index, a, b, c, tell, lift, uncurry,
      bald_input_types.SymbolValue.get, bind_ok, bind_tc_ok, ite_true, ite_false, Bool.false_eq_true]
  · simp only [bald_output_apply_merge.symbol_value, bald_input_types.SymbolId.index, b, lift, bind_ok, bind_tc_ok, ite_true]
    split <;> simp only [a, c, tell, uncurry, bald_input_types.SymbolValue.get, lift, bind_ok, bind_tc_ok, ite_true]

/-- Neither path of the loop lets such a relocation pass. -/
theorem row_deferred (D I d : Bool) (same : S.values.val.length = S.symbol_flags.val.length) {l : L} {s : Slice Std.U8}
    (p : Deferred look l S r t n k) (room : k.val ≤ s.val.length) :
    row.Section.direct S s r = ok (false, s) ∧ ∃ e, row.Section.row M D I look S l d s r = ok (.Err e, l, d, s) := by
  obtain ⟨f, flag, set_⟩ := p.flag
  constructor
  · rcases direct_word (s := s) p.toRecord same with h | ⟨_, _, _, g, _, _, here, free, _⟩
    · exact h
    · rw [flag] at here
      cases here
      exact absurd (ordinary free (by simp [SPECIAL, bald_input_types.symbol_flags.MERGE, bald_input_types.symbol_flags.DISCARDED,
        bald_input_types.symbol_flags.TLS, bald_input_types.symbol_flags.DEFERRED, bald_input_types.symbol_flags.UNBOUND_IMPORT,
        bald_input_types.symbol_flags.RECOVER_DISCARDED])) set_
  · obtain ⟨e, value⟩ := value_deferred (M := M) p.count flag set_
    refine ⟨e, row_kept D I d p.unedited ?_⟩
    have x : ¬ k > Slice.len s := by simp [UScalar.lt_equiv]; omega
    have y : ¬ (UScalar.cast .Usize n : Std.Usize) ≥ Slice.len S.values := by have := p.count; simp [UScalar.le_equiv]; omega
    have dead : row.Section.dead S n = ok none := by simp only [row.Section.dead, p.live]
    stops [row.Section.general, p.offset, x, p.type, p.kind, p.symbol, bald_input_types.SymbolId.from_u32,
      bald_input_types.SymbolId.index, y, dead, uncurry, p.own, value]

/-- The loop does not get past such a relocation, whatever the relocations before it are, as long as they are
ones that the reference knows. -/
theorem loop_deferred (D : Bool) (speaks : Speaks σ) (same : S.values.val.length = S.symbol_flags.val.length)
    (relas : bald_reloc_records.Relocations) (stop : Std.Usize) {rs : List bald_elf_abi.Rela} {xs : List Known} {l l' : L}
    (all : Follows M look S size rs xs l l') (checked : ∀ x ∈ xs, Checked S x) (p : Deferred look l' S r t n k) (inside : k.val ≤ size)
    (first : Std.Usize) (s : Slice Std.U8) (d : Bool) (count : first.val + rs.length < stop.val)
    (read : ∀ j (h : j < rs.length) (i : Std.Usize), i.val = first.val + j → bald_reloc_records.Relocations.at relas i = ok rs[j])
    (here : ∀ i : Std.Usize, i.val = first.val + rs.length → bald_reloc_records.Relocations.at relas i = ok r)
    (long : s.val.length = size) (big : Roomy s) :
    ∃ e l1 u, run_loop M D false look S S.base S.shared_dyn S.branch_routes S.weak_calls S.unallocated S.tombstone S.tls_offsets S.debug S.dtp
      S.deletions S.jump_flip S.first_edit S.direct_words l s relas stop d first = ok (.Err e, l1, u) := by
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
  have top : stop.val ≤ Std.Usize.max := by scalar_tac
  induction all generalizing first s with
  | @nil l0 =>
    simp only [List.length_nil, Nat.add_zero] at count here
    obtain ⟨m, add, wrap, _⟩ := Straight.plusSize first 1#usize (by simp; omega)
    obtain ⟨slow, e, bad⟩ := row_deferred (M := M) D false d same p (long ▸ inside)
    have h : first < stop := by simp [UScalar.lt_equiv]; omega
    refine ⟨e, l0, s, ?_⟩
    rw [run_loop, loop.eq_def]
    stops [run_loop.body, h, here first rfl, add, wrap, slow, bad, uncurry]
  | @skip r1 rs xs l l' quiet _ ih =>
    simp only [List.length_cons] at count here
    obtain ⟨m, _, _, next⟩ := Straight.plusSize first 1#usize (by simp; omega)
    have next : m.val = first.val + 1 := next
    obtain ⟨slow, way⟩ := row_quiet (M := M) (look := look) (l := l) D false d (long ▸ quiet)
    exact go (by omega) ⟨r1, read 0 (by simp) first (by simp), Stores.none s, .inr ⟨false, slow, way, by simpa using next⟩⟩
      (ih checked p m s (by omega) (fun j h i at_ => by have := read (j + 1) (by simp; omega) i (by omega); simpa using this)
        (fun i at_ => here i (by omega)) long big)
  | @cons x rs xs l l1 l' a reads _ ih =>
    subst long
    have room := a.room
    simp only [List.length_cons] at count here
    obtain ⟨m, add, wrap, next⟩ := Straight.plusSize first 1#usize (by simp; omega)
    have next : m.val = first.val + 1 := next
    have now : bald_reloc_records.Relocations.at relas first = ok x.rela := read 0 (by simp) first (by simp)
    cases fits : x.rule.holds x.field.value with
    | false =>
      obtain ⟨slow, e, u, bad⟩ := known_refused (M := M) (look := look) D d speaks same a (checked x (by simp)) reads fits big
      have h : first < stop := by simp [UScalar.lt_equiv]; omega
      refine ⟨e, l1, u, ?_⟩
      rw [run_loop, loop.eq_def]
      stops [run_loop.body, h, now, add, wrap, slow, bad, uncurry]
    | true =>
      obtain ⟨u, is, way⟩ := known_step D false d same a reads fits big
      have len : u.val.length = s.val.length := by rw [is, List.length_setSlice!]
      have st : Stores s [(x.offset.val, _)] u := Stores.one (by rw [stored_length]; exact room) is
      refine go (by omega) ⟨x.rela, now, st, ?_⟩ (ih (fun y my => checked y (List.mem_cons_of_mem _ my)) p m u (by omega)
        (fun j h i at_ => by have := read (j + 1) (by simp; omega) i (by omega); simpa using this)
        (fun i at_ => here i (by omega)) len (by unfold Roomy at big ⊢; rw [len]; exact big))
      rcases way with ⟨h, k⟩ | ⟨h, g⟩
      · exact .inl ⟨h, next, k, rfl⟩
      · exact .inr ⟨false, h, g, by simpa using next⟩

/-- Bald refuses a loaded section of a static executable with a relocation against a deferred symbol. -/
theorem section_deferred (D : Bool) (speaks : Speaks σ) (same : S.values.val.length = S.symbol_flags.val.length)
    (relas : bald_reloc_records.Relocations) (first stop : Std.Usize) {rs : List bald_elf_abi.Rela} {xs : List Known} {l l' : L} (s : Slice Std.U8)
    (all : Follows M look S s.val.length rs xs l l') (checked : ∀ x ∈ xs, Checked S x) (p : Deferred look l' S r t n k)
    (inside : k.val ≤ s.val.length) (count : first.val + rs.length < stop.val)
    (read : ∀ j (h : j < rs.length) (i : Std.Usize), i.val = first.val + j → bald_reloc_records.Relocations.at relas i = ok rs[j])
    (here : ∀ i : Std.Usize, i.val = first.val + rs.length → bald_reloc_records.Relocations.at relas i = ok r) (big : Roomy s) :
    ∃ e l1 u, run M D false look S l s relas first stop = ok (.Err e, l1, u) :=
  loop_deferred D speaks same relas stop all checked p inside first s false count read here rfl big

#print axioms value_deferred
#print axioms section_deferred

end Apply
