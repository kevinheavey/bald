import ApplySection

/-! A static executable that GNU ld's rules lay out, with no relaxation. The
section's own state then follows from the linker's tables. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
open LinkBytes
set_option linter.unusedSimpArgs false

namespace Apply
variable {σ : Type} [Foreign σ] [ForeignCalls σ] {L : Type}

/-- The state of the section is that of a static executable. -/
structure Settled (S : Section (σ := σ)) : Prop where
  shared : S.layout.shared = false
  pie : S.layout.pie = false
  gnu : S.layout.lld = false
  unapplied : S.layout.unapplied = none
  whole : bald_layout_placement.Deletions.is_empty S.layout.deletions = ok true
  preempted : S.shared_dyn = none
  routes : S.branch_routes = none
  weak : S.weak_calls = false
  tls : S.tls_offsets = false
  live : S.debug = none
  kept : S.deletions = none
  flip : S.jump_flip = none
  guard : S.values.val.length = S.symbol_flags.val.length

/-- What the linker's tables say about the section and the output. -/
structure Tables (job : bald_output_apply_types.Job) (obj : bald_input_types.ObjectFile) (layout : bald_output_apply_types.RelocationLayout (σ := σ))
    (values : Slice bald_input_types.SymbolValue) (flags : Slice Std.U8) : Prop where
  shared : layout.shared = false
  pie : layout.pie = false
  gnu : layout.lld = false
  unapplied : layout.unapplied = none
  alone : layout.dynamic = none
  routes : layout.branch_routes = none
  whole : bald_layout_placement.Deletions.is_empty layout.deletions = ok true
  kept : bald_layout_placement.Deletions.section layout.deletions job.section = ok none
  flip : std.collections.hash.map.HashMap.get (core.borrow.Borrow.Blanket bald_input_types.InputSectionId)
    bald_input_types.InputSectionId.Insts.CoreCmpEq layout.x86_jump_flips job.section = ok none
  header : (UScalar.cast .Usize job.section.section : Std.Usize).val < obj.sections.val.length
  has_values : layout.values.val[(UScalar.cast .Usize job.section.file : Std.Usize).val]? = some values
  has_flags : layout.symbol_flags.val[(UScalar.cast .Usize job.section.file : Std.Usize).val]? = some flags
  guard : values.val.length ≤ flags.val.length
  /-- These lookups return. Nothing here depends on what they find. -/
  folded : ∃ b, bald_folded_sections.FoldedSections.is_empty layout.icf_folded = ok b
  dtp : ∃ x, bald_output_apply_routing.tls.DtpRelocations.new layout.arch = ok x
  tombstone : ∃ x, bald_output_apply_routing.discarded.tombstone obj job.section.section layout.dead_reloc layout.lld = ok x

/-- The state of a section of any output without deleted bytes, in GNU mode. -/
structure Whole (S : Section (σ := σ)) : Prop where
  gnu : S.layout.lld = false
  whole : bald_layout_placement.Deletions.is_empty S.layout.deletions = ok true
  routes : S.branch_routes = none
  tls : S.tls_offsets = false
  live : S.debug = none
  kept : S.deletions = none
  flip : S.jump_flip = none
  guard : S.values.val.length = S.symbol_flags.val.length

/-- The same for an executable: static or not, and at a fixed place or not. -/
structure Steady (S : Section (σ := σ)) : Prop extends Whole S where
  shared : S.layout.shared = false
  preempted : S.shared_dyn = none

/-- What the tables say for any output in GNU mode, if the section keeps its bytes. -/
structure Laid (job : bald_output_apply_types.Job) (obj : bald_input_types.ObjectFile) (layout : bald_output_apply_types.RelocationLayout (σ := σ))
    (values : Slice bald_input_types.SymbolValue) (flags : Slice Std.U8) : Prop where
  gnu : layout.lld = false
  routes : layout.branch_routes = none
  whole : bald_layout_placement.Deletions.is_empty layout.deletions = ok true
  kept : bald_layout_placement.Deletions.section layout.deletions job.section = ok none
  flip : std.collections.hash.map.HashMap.get (core.borrow.Borrow.Blanket bald_input_types.InputSectionId)
    bald_input_types.InputSectionId.Insts.CoreCmpEq layout.x86_jump_flips job.section = ok none
  header : (UScalar.cast .Usize job.section.section : Std.Usize).val < obj.sections.val.length
  has_values : layout.values.val[(UScalar.cast .Usize job.section.file : Std.Usize).val]? = some values
  has_flags : layout.symbol_flags.val[(UScalar.cast .Usize job.section.file : Std.Usize).val]? = some flags
  guard : values.val.length ≤ flags.val.length
  folded : ∃ b, bald_folded_sections.FoldedSections.is_empty layout.icf_folded = ok b
  dtp : ∃ x, bald_output_apply_routing.tls.DtpRelocations.new layout.arch = ok x
  tombstone : ∃ x, bald_output_apply_routing.discarded.tombstone obj job.section.section layout.dead_reloc layout.lld = ok x

omit [ForeignCalls σ] in
theorem Tables.laid [ForeignCalls σ] {job : bald_output_apply_types.Job} {obj : bald_input_types.ObjectFile} {layout : bald_output_apply_types.RelocationLayout (σ := σ)}
    {values : Slice bald_input_types.SymbolValue} {flags : Slice Std.U8} (t : Tables job obj layout values flags) : Laid job obj layout values flags :=
  ⟨t.gnu,t.routes,t.whole,t.kept,t.flip,t.header,t.has_values,t.has_flags,t.guard,t.folded,t.dtp,t.tombstone⟩

/-- The layout for the loader, which `Section::new` only keeps for a shared library. -/
def replaceable (layout : bald_output_apply_types.RelocationLayout (σ := σ)) : Option (bald_output_apply_types.DynamicLayout (σ := σ)) := layout.dynamic.filter (·.shared)

/-- What `Section::new` keeps of its arguments, next to `Whole`. -/
structure Made (S : Section (σ := σ)) (job : bald_output_apply_types.Job) (obj : bald_input_types.ObjectFile) (resolution : bald_resolve_types.Resolution (σ := σ))
    (layout : bald_output_apply_types.RelocationLayout (σ := σ)) (src : Slice Std.U8) (base : Std.Usize) (values : Slice bald_input_types.SymbolValue) (flags : Slice Std.U8) : Prop where
  preempted : S.shared_dyn = replaceable layout
  /-- Only code of a file with a loader calls absent functions through the PLT. -/
  weak : S.weak_calls = true → layout.dynamic ≠ none
  same_job : S.job = job
  same_obj : S.obj = obj
  same_resolution : S.resolution = resolution
  same_layout : S.layout = layout
  same_src : S.src = src
  same_base : S.base = base
  same_values : S.values = values
  same_flags : S.symbol_flags.val = flags.val.take values.val.length

/-- **What `Section::new` makes of the tables**, for a section of any output. -/
theorem new_whole (M : Bool) (job : bald_output_apply_types.Job) (obj : bald_input_types.ObjectFile) (resolution : bald_resolve_types.Resolution (σ := σ))
    (layout : bald_output_apply_types.RelocationLayout (σ := σ)) (src : Slice Std.U8) (base : Std.Usize)
    {values : Slice bald_input_types.SymbolValue} {flags : Slice Std.U8} (t : Laid job obj layout values flags) :
    ∃ S, Section.new M false job obj resolution layout src base = ok S ∧ Whole S ∧ Made S job obj resolution layout src base values flags := by
  have look {α : Type} (x : Slice α) (i : Std.Usize) {v : α} (h : x.val[i.val]? = some v) : Slice.index_usize x i = ok v := by
    have : x[i]? = some v := h
    simp only [Slice.index_usize, this]
  have a : Slice.index_usize obj.sections (UScalar.cast .Usize job.section.section) = ok (obj.sections.val[(UScalar.cast .Usize job.section.section : Std.Usize).val]'t.header) :=
    look _ _ (List.getElem?_eq_getElem t.header)
  have b : Slice.index_usize layout.values (UScalar.cast .Usize job.section.file) = ok values := look _ _ t.has_values
  have c : Slice.index_usize layout.symbol_flags (UScalar.cast .Usize job.section.file) = ok flags := look _ _ t.has_flags
  have alloc : bald_elf_types.SHF_ALLOC = ok 2#u64 := by unfold bald_elf_types.SHF_ALLOC; rfl
  have exec : bald_elf_types.SHF_EXECINSTR = ok 4#u64 := by unfold bald_elf_types.SHF_EXECINSTR; rfl
  have cut : ∃ f : Slice Std.U8, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) flags { «end» := Slice.len values } = ok f ∧
      f.val = flags.val.take values.val.length := by
    have within : Slice.len values ≤ flags.length := t.guard
    refine ⟨_, by simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice, core.slice.index.SliceIndexRangeToUsizeSlice.index, within, ite_true]; rfl, ?_⟩
    simp [List.slice]
  obtain ⟨f, cut, is⟩ := cut
  obtain ⟨e, folded⟩ := t.folded
  obtain ⟨g, dtp⟩ := t.dtp
  obtain ⟨h, tomb⟩ := t.tombstone
  have dynamic : find_dynamic layout = ok (replaceable layout) := by
    unfold find_dynamic replaceable
    cases layout.dynamic with
    | none => simp only [core.option.Option.as_ref, core.option.Try.branch, core.option.FromResidual.from_residual, bind_ok, bind_tc_ok, Option.filter_none]
    | some d => cases on_ : d.shared <;> simp [core.option.Option.as_ref, core.option.Try.branch, on_, Option.filter]
  have routes (x : Std.U64) : find_routes layout x = ok none := by
    simp only [find_routes, exec, lift, t.routes, core.option.Try.branch, core.option.FromResidual.from_residual, bind_ok, bind_tc_ok, ite_self]
  have dead (x : Bool) : ∃ y, find_tombstone job obj layout x = ok y := by
    cases x with
    | false => exact ⟨none, by simp only [find_tombstone, Bool.false_eq_true, ite_false]⟩
    | true =>
      cases h <;> exact ⟨_, by simp only [find_tombstone, bald_input_types.InputSectionId.impl.section, tomb, lift, core.option.Try.branch,
        core.option.FromResidual.from_residual, bind_ok, bind_tc_ok, ite_true]; rfl⟩
  obtain ⟨y, dead⟩ := dead ((obj.sections.val[(UScalar.cast .Usize job.section.section : Std.Usize).val]'t.header).sh_flags &&& 2#u64 = 0#u64)
  have none_ (α : Type) : core.option.Option.is_none (none : Option α) = true := rfl
  have made : ∃ S, Section.new M false job obj resolution layout src base = ok S ∧ S.shared_dyn = replaceable layout ∧ S.branch_routes = none ∧
      (S.weak_calls = true → layout.dynamic ≠ none) ∧ S.tls_offsets = false ∧ S.debug = none ∧ S.deletions = none ∧ S.jump_flip = none ∧ S.job = job ∧ S.obj = obj ∧
      S.resolution = resolution ∧ S.layout = layout ∧ S.src = src ∧ S.base = base ∧ S.values = values ∧ S.symbol_flags = f := by
    cases loader : layout.dynamic with
    | none =>
      have some_ : core.option.Option.is_some layout.dynamic = false := by rw [loader]; rfl
      refine ⟨?S, ?_, ?_⟩
      rotate_left 1
      · simp only [Section.new, bald_input_types.InputSectionId.impl.file, bald_input_types.InputSectionId.impl.section, bald_input_types.FileId.index,
          bald_input_types.SectionId.index, a, b, c, alloc, t.kept, t.flip, some_, cut, dynamic, routes, dead, find_debug, dtp,
          find_edit, untouched, none_, t.whole, folded, lift, bind_ok, bind_tc_ok, ite_true, ite_false, Bool.false_eq_true, Bool.false_and]
        rfl
      · simp only [and_self, false_implies, Bool.false_eq_true]
    | some d =>
      have some_ : core.option.Option.is_some layout.dynamic = true := by rw [loader]; rfl
      refine ⟨?T, ?_, ?_⟩
      rotate_left 1
      · simp only [Section.new, bald_input_types.InputSectionId.impl.file, bald_input_types.InputSectionId.impl.section, bald_input_types.FileId.index,
          bald_input_types.SectionId.index, a, b, c, alloc, exec, t.kept, t.flip, some_, cut, dynamic, routes, dead, find_debug, dtp,
          find_edit, untouched, none_, t.whole, folded, lift, bind_ok, bind_tc_ok, ite_true, ite_false, Bool.false_eq_true, Bool.false_and]
        rfl
      · simp only [and_self, ne_eq, reduceCtorEq, not_false_eq_true, implies_true]
  obtain ⟨S, new, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := made
  refine ⟨S, new, ⟨by rw [h11, t.gnu], by rw [h11, t.whole], h2, h4, h5, h6, h7, ?_⟩, ⟨h1, h3, h8, h9, h10, h11, h12, h13, h14, by rw [h15, is]⟩⟩
  rw [h14, h15, is, List.length_take, Nat.min_eq_left t.guard]

#print axioms new_whole

/-- For a program: static or not, and at a fixed place or not. -/
theorem Made.steady {S : Section (σ := σ)} {job : bald_output_apply_types.Job} {obj : bald_input_types.ObjectFile} {resolution : bald_resolve_types.Resolution (σ := σ)}
    {layout : bald_output_apply_types.RelocationLayout (σ := σ)} {src : Slice Std.U8} {base : Std.Usize} {values : Slice bald_input_types.SymbolValue} {flags : Slice Std.U8}
    (h : Made S job obj resolution layout src base values flags) (whole : Whole S) (shared : layout.shared = false) (program : ∀ d, layout.dynamic = some d → d.shared = false) : Steady S := by
  refine ⟨whole, by rw [h.same_layout, shared], h.preempted.trans ?_⟩
  unfold replaceable
  cases loader : layout.dynamic with
  | none => rfl
  | some d => simp [program d loader]

theorem new_settled (M : Bool) (job : bald_output_apply_types.Job) (obj : bald_input_types.ObjectFile) (resolution : bald_resolve_types.Resolution (σ := σ))
    (layout : bald_output_apply_types.RelocationLayout (σ := σ)) (src : Slice Std.U8) (base : Std.Usize)
    {values : Slice bald_input_types.SymbolValue} {flags : Slice Std.U8} (t : Tables job obj layout values flags) :
    ∃ S, Section.new M false job obj resolution layout src base = ok S ∧ Settled S ∧ S.job = job ∧ S.layout = layout ∧ S.base = base ∧
      S.values = values ∧ S.symbol_flags.val = flags.val.take values.val.length := by
  obtain ⟨S, new, w, h⟩ := new_whole M job obj resolution layout src base t.laid
  have weak : S.weak_calls = false := Bool.eq_false_iff.mpr fun on_ => h.weak on_ t.alone
  exact ⟨S, new, ⟨by rw [h.same_layout, t.shared], by rw [h.same_layout, t.pie], w.gnu, by rw [h.same_layout, t.unapplied], w.whole,
    h.preempted.trans (by unfold replaceable; rw [t.alone]; rfl), w.routes, weak, w.tls, w.live, w.kept, w.flip, w.guard⟩,
    h.same_job, h.same_layout, h.same_base, h.same_values, h.same_flags⟩

#print axioms new_settled

/-- An ordinary symbol of the input file, with its address in the linker's table. -/
structure Plainly (look : Lookups L) (l : L) (S : Section (σ := σ)) (n : Std.U32) (w : Std.U64) : Prop where
  value : S.values.val[n.val]? = some w
  flag : ∃ f, S.symbol_flags.val[n.val]? = some f ∧ f &&& SPECIAL = 0#u8
  own : look.merges l (UScalar.cast .Usize n) = ok false
  nonzero : w ≠ 0#u64

/-- The number of a symbol, as `ApplyInput` has it, is the one in the record. -/
theorem symbol_back (n : Std.U32) : bald_input_types.SymbolId.from_usize_unchecked (UScalar.cast .Usize n) = ok n := by
  have small : (UScalar.cast .Usize n : Std.Usize) ≤ UScalar.cast .Usize core.num.U32.MAX := by
    have := n.hBounds
    rw [UScalar.le_equiv, number, number]
    simp [core.num.U32.MAX, U32.max, U32.rMax] at this ⊢; omega
  have back : (UScalar.cast .U32 (UScalar.cast .Usize n : Std.Usize) : Std.U32) = n := by
    apply (UScalar.eq_equiv _ _).mpr
    rw [UScalar.cast_val_eq, number]; exact Nat.mod_eq_of_lt n.hBounds
  simp only [bald_input_types.SymbolId.from_usize_unchecked, lift, massert, small, back, bind_ok, bind_tc_ok, ite_true]

omit [ForeignCalls σ] in
/-- A symbol of a record has a name for the linker. -/
theorem named_symbol {S : Section (σ := σ)} (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (v a : Std.I64) : ∃ target, Named (input S r t n k v a) target := by
  exact ⟨⟨S.job.section.file, n⟩, S.job.section.file, n, rfl, symbol_back n, rfl⟩

theorem Settled.steady {S : Section (σ := σ)} (h : Settled S) : Steady S := ⟨⟨h.gnu,h.whole,h.routes,h.tls,h.live,h.kept,h.flip,h.guard⟩,h.shared,h.preempted⟩

/-- A symbol with an address of its own needs nothing else, also if it is thread-local. -/
theorem whole_plain {S : Section (σ := σ)} {look : Lookups L} {l : L} {n : Std.U32} {w : Std.U64} (M : Bool) (settled : Whole S) {r : bald_elf_abi.Rela} {t : Std.U32} {k : Std.Usize}
    (rec : Record S r t n k) (kind : t ≠ bald_elf_types.R_X86_64_NONE) (value : S.values.val[n.val]? = some w) (nonzero : w ≠ 0#u64) (own : look.merges l (UScalar.cast .Usize n) = ok false)
    {f : Std.U8} (flag : S.symbol_flags.val[n.val]? = some f) (merge : f &&& bald_input_types.symbol_flags.MERGE = 0#u8) (deferred : f &&& bald_input_types.symbol_flags.DEFERRED = 0#u8) :
    Plain M look l S r t n k (UScalar.hcast .I64 w) r.r_addend := by
  have inside : n.val < S.values.val.length := (List.getElem?_eq_some_iff.mp value).1
  have some_ : (UScalar.hcast .I64 w : Std.I64) ≠ 0#i64 := by
    intro h
    apply nonzero
    have h : w.bv.setWidth 64 = 0#64 := congrArg IScalar.bv h
    exact (UScalar.eq_equiv_bv_eq _ _).mpr (by simpa using h)
  have a : Slice.index_usize S.values (UScalar.cast .Usize n) = ok w := by simp [Slice.index_usize, number, value]
  have b : Slice.index_usize S.symbol_flags (UScalar.cast .Usize n) = ok f := fetch _ _ _ (by rw [number]; exact flag)
  have c : (f &&& bald_input_types.symbol_flags.MERGE != 0#u8) = false := by simp [merge]
  have e : (f &&& bald_input_types.symbol_flags.DEFERRED != 0#u8) = false := by simp [deferred]
  exact { rec with
    kind := kind, count := inside, live := .inl settled.live, own := own, nonzero := some_, unedited := .inr ⟨.inl settled.kept, .inl settled.flip⟩
    value := ⟨w, w, by
      cases M <;> simp only [bald_output_apply_merge.symbol_value, bald_input_types.SymbolId.index, a, b, c, e, lift, uncurry,
        bald_input_types.SymbolValue.get, bind_ok, bind_tc_ok, ite_true, ite_false, Bool.false_eq_true], nonzero, by
      simp only [row.Section.tls_offset, settled.tls, ite_false, Bool.false_eq_true, bind_ok, bind_tc_ok], rfl⟩
    addend := by simp only [row.Section.moved_addend, settled.whole, bind_ok, bind_tc_ok, ite_true, ite_self] }

theorem settled_plain {S : Section (σ := σ)} {look : Lookups L} {l : L} {n : Std.U32} {w : Std.U64} (M : Bool) (settled : Settled S) {r : bald_elf_abi.Rela} {t : Std.U32} {k : Std.Usize}
    (rec : Record S r t n k) (kind : t ≠ bald_elf_types.R_X86_64_NONE) (value : S.values.val[n.val]? = some w) (nonzero : w ≠ 0#u64) (own : look.merges l (UScalar.cast .Usize n) = ok false)
    {f : Std.U8} (flag : S.symbol_flags.val[n.val]? = some f) (merge : f &&& bald_input_types.symbol_flags.MERGE = 0#u8) (deferred : f &&& bald_input_types.symbol_flags.DEFERRED = 0#u8) :
    Plain M look l S r t n k (UScalar.hcast .I64 w) r.r_addend := whole_plain M settled.steady.toWhole rec kind value nonzero own flag merge deferred

/-- In a static executable the section theorem's conditions on such a symbol's relocations are the reference's own ones. -/
theorem static_known {S : Section (σ := σ)} {look : Lookups L} {l : L} {n : Std.U32} {w : Std.U64} (M : Bool) (settled : Settled S)
    (p : Plainly look l S n w) {r : bald_elf_abi.Rela} {t : Std.U32} {k : Std.Usize} (rec : Record S r t n k)
    (m : SystemLink.Meaning) (symbol : m.symbol = w.val) (branch : m.branch = m.symbol) (thread : m.thread = S.layout.tp_addr.val)
    (code : t.val ∈ plainCodes) {rule : SystemLink.Rule} (is : SystemLink.X86.rule t.val = some rule)
    (address : Nat) (place : At (input S r t n k (UScalar.hcast .I64 w) r.r_addend).place address) {size : Nat}
    (room : k.val + rule.width ≤ size) :
    let x : Known := ⟨r, t, n, k, UScalar.hcast .I64 w, r.r_addend, m, address, rule⟩
    Agrees S size x ∧ Reads M look S x l l := by
  obtain ⟨f, flag, free⟩ := p.flag
  have plain : Plain M look l S r t n k (UScalar.hcast .I64 w) r.r_addend := by
    refine settled_plain M settled rec (by rintro rfl; simp [plainCodes, bald_elf_types.R_X86_64_NONE] at code) p.value p.nonzero p.own flag (ordinary free ?_) (ordinary free ?_) <;>
      simp [SPECIAL, bald_input_types.symbol_flags.MERGE, bald_input_types.symbol_flags.DISCARDED, bald_input_types.symbol_flags.TLS, bald_input_types.symbol_flags.DEFERRED,
        bald_input_types.symbol_flags.UNBOUND_IMPORT, bald_input_types.symbol_flags.RECOVER_DISCARDED]
  have fixed : Fixed (input S r t n k (UScalar.hcast .I64 w) r.r_addend) :=
    ⟨settled.shared, settled.pie, settled.gnu, settled.unapplied, settled.preempted, settled.routes, plain.nonzero, named_symbol r t n k _ _⟩
  have at_ : At (UScalar.hcast .I64 w) m.symbol := by rw [symbol]; exact Is.unsigned w
  exact ⟨⟨is, fun s => fixed_finds s _ m fixed at_ branch (by rw [thread]; exact Is.unsigned _) code, place, room⟩, .plain plain⟩

#print axioms static_known

end Apply
