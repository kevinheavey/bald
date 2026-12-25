import ReturnsOutside

/-! Small functions about flags and names return. -/
open Aeneas Aeneas.Std Result ParseReturns
namespace bald_input_parse
variable {σ : Type} [Foreign σ] [Calls σ]

theorem lift_returns {α : Type} {x : α} : Returns (lift x) := ⟨x,rfl⟩

/-- A shift by a constant below the width. -/
theorem left_returns {ty} {x : UScalar ty} {n : Std.I32} (h : 0 ≤ n.val ∧ n.val < ty.numBits) : Returns (x <<< n) :=
  specified (UScalar.ShiftLeft_IScalar_spec x n _ h.1 h.2 rfl)

theorem right_returns {ty} {x : UScalar ty} {n : Std.I32} (h : 0 ≤ n.val ∧ n.val < ty.numBits) : Returns (x >>> n) :=
  specified (UScalar.ShiftRight_IScalar_spec x n h.1 h.2)

macro_rules | `(tactic| called) => `(tactic| exact lift_returns)
macro_rules | `(tactic| called) => `(tactic| (refine left_returns ?_; simp; done))
macro_rules | `(tactic| called) => `(tactic| (refine right_returns ?_; simp; done))

/-- A test of every element, such as the comparison of two texts. -/
theorem fact_all_returns {α : Type} {f : α → Result Bool} (h : ∀ x, Returns (f x)) : ∀ l : List α, Returns (List.allM f l) := by
  intro l
  induction l with
  | nil => exact value
  | cons x l ih =>
    rw [List.allM]
    refine step (h x) fun b _ => ?_
    cases b with
    | false => exact value
    | true => exact ih

macro_rules | `(tactic| called) => `(tactic| exact fact_all_returns (fun _ => step ⟨_,rfl⟩ fun _ _ => ⟨_,rfl⟩) _)
macro_rules | `(tactic| called) => `(tactic| exact fact_all_returns (fun _ => ⟨_,rfl⟩) _)

/-- A constant that is a shifted bit. -/
macro "a_bit" : tactic => `(tactic| first | exact lift_returns | exact left_returns (by constructor <;> decide))

theorem atexit_returns : Returns bald_section_class.features.LIBC_ATEXIT := by
  unfold bald_section_class.features.LIBC_ATEXIT; a_bit

theorem tls_returns : Returns bald_elf_types.SHF_TLS := by unfold bald_elf_types.SHF_TLS; a_bit
theorem mapped_returns : Returns bald_elf_types.SHF_ALLOC := by unfold bald_elf_types.SHF_ALLOC; a_bit
theorem order_returns : Returns bald_elf_types.SHF_LINK_ORDER := by unfold bald_elf_types.SHF_LINK_ORDER; a_bit
theorem merged_returns : Returns bald_elf_types.SHF_MERGE := by unfold bald_elf_types.SHF_MERGE; a_bit
theorem retain_returns : Returns bald_section_class.SHF_GNU_RETAIN := by
  unfold bald_section_class.SHF_GNU_RETAIN bald_elf_types.SHF_GNU_RETAIN; a_bit
theorem grouped_returns : Returns bald_elf_types.SHF_GROUP := by unfold bald_elf_types.SHF_GROUP; a_bit
theorem run_returns : Returns bald_elf_types.SHF_EXECINSTR := by
  unfold bald_elf_types.SHF_EXECINSTR; a_bit
theorem fact_note_returns : Returns bald_section_class.features.STACK_NOTE := by unfold bald_section_class.features.STACK_NOTE; a_bit
theorem exec_returns : Returns bald_section_class.features.STACK_EXEC := by unfold bald_section_class.features.STACK_EXEC; a_bit

attribute [returns ↓] atexit_returns tls_returns mapped_returns order_returns merged_returns retain_returns grouped_returns run_returns fact_note_returns exec_returns

theorem profile_returns : Returns bald_section_class.features.CG_PROFILE := by
  unfold bald_section_class.features.CG_PROFILE; a_bit

attribute [returns ↓] profile_returns

/-- A flag times a byte. -/
@[returns ↓] theorem flagged_returns {b : Bool} {g : Std.U8} : Returns (core.convert.num.FromU16Bool.from b * core.convert.num.FromU16U8.from g) := by
  have small : (core.convert.num.FromU16Bool.from b).val ≤ 1 := by cases b <;> decide
  have byte : (core.convert.num.FromU16U8.from g).val ≤ 255 := by scalar_tac
  have : (core.convert.num.FromU16Bool.from b).val * (core.convert.num.FromU16U8.from g).val ≤ 1 * 255 := Nat.mul_le_mul small byte
  exact specified (Std.U16.mul_spec (by scalar_tac))

/-- A constant shifted by a constant. -/
theorem left_value {x z : Std.U64} {n : Std.I32} (h : x <<< n = ok z) (inside : 0 ≤ n.val ∧ n.val < 64) :
    z.val = (x.val <<< IScalar.toNat n) % 2^64 := by
  have spec := UScalar.ShiftLeft_IScalar_spec x n _ inside.1 inside.2 rfl
  rw [h] at spec
  simp only [WP.spec_ok] at spec
  simpa [UScalar.size_def] using spec.1

theorem gap_returns {x y : Std.U64} (high : 1#u64 <<< 31#i32 = ok x) (low : 16#u64 <<< 20#i32 = ok y) : Returns (x - y) := by
  have big := left_value high (by constructor <;> decide)
  have little := left_value low (by constructor <;> decide)
  refine specified (Std.U64.sub_spec ?_)
  rw [big,little]
  decide

/-- Only the translation with overflow checks can fail at the subtraction. -/
macro "over_gap " h:ident l:ident : tactic =>
  `(tactic| refine step (by first | exact lift_returns | exact gap_returns $h $l) fun _ _ => ?_)

theorem short_returns {n : Std.Usize} (small : n.val < 4294967295) : Returns (massert (n < UScalar.cast .Usize core.num.U32.MAX)) := by
  unfold massert
  rw [ite_eq_left]
  · exact value
  · have top : (UScalar.cast .Usize core.num.U32.MAX).val = 4294967295 := by simp [core.num.U32.MAX,Std.U32.rMax]
    show n.val < (UScalar.cast .Usize core.num.U32.MAX).val
    omega

/-- Only the translation with overflow checks has the assertion and a sum that can fail. -/
macro "checked_length " small:ident : tactic =>
  `(tactic| first
      | (over i top
         cases ParseRun.same top
         refine step (short_returns $small) fun _ _ => ?_
         over i1 low
         cases ParseRun.same low
         exact step (specified (Std.U32.add_spec (by scalar_tac))) fun _ _ => value)
      | through)

theorem none_or_returns {α F : Type} {inst : core.ops.function.FnOnce F α Bool} {o : Option α} {f}
    (h : ∀ x, Returns (inst.call_once f x)) : Returns (core.option.Option.is_none_or inst o f) := by
  cases o with
  | none => exact ⟨_,rfl⟩
  | some x => exact h x

macro_rules | `(tactic| called) => `(tactic| exact none_or_returns fun _ => ⟨_,rfl⟩)

theorem class_returns {x} : Returns (bald_section_class.SectionClass.of x) := by
  unfold bald_section_class.SectionClass.of
  through

theorem named_returns {c} : Returns (bald_section_class.SectionClass.named c) := by
  unfold bald_section_class.SectionClass.named
  through

theorem strip_returns {n : Std.Usize} {s : Slice Std.U8} {a : Std.Array Std.U8 n} :
    Returns (core.slice.Slice.strip_prefix (Array.Insts.CoreSliceSlicePattern Std.U8 n) core.cmp.PartialEqU8 s a) := by
  unfold core.slice.Slice.strip_prefix
  through

attribute [returns ↓] class_returns named_returns strip_returns

theorem name_group_returns {s} : Returns (bald_section_class.features.name_group s) := by
  unfold bald_section_class.features.name_group
  through

@[returns ↓] theorem split_dwarf_returns {s} : Returns (bald_section_class.features.split_dwarf s) := by
  unfold bald_section_class.features.split_dwarf
  through

theorem excluded_modes_returns {x s} : Returns (bald_section_class.features.excluded_modes x s) := by
  unfold bald_section_class.features.excluded_modes
  through

attribute [returns ↓] name_group_returns excluded_modes_returns

@[returns ↓] theorem GsymMeta_Insts_CoreCloneClone_clone_returns : ∀ x0, Returns (bald_input_facts.member.GsymMeta.Insts.CoreCloneClone.clone x0) := by
  unfold bald_input_facts.member.GsymMeta.Insts.CoreCloneClone.clone
  intros; called

@[returns ↓] theorem GsymMeta_replace_flags_returns : ∀ x0 x1 x2, Returns (bald_input_facts.member.GsymMeta.replace_flags x0 x1 x2) := by
  unfold bald_input_facts.member.GsymMeta.replace_flags
  intros
  through

@[returns ↓] theorem GsymMeta_STANDALONE_FUNCTION_returns : Returns (bald_input_facts.member.GsymMeta.STANDALONE_FUNCTION) := by
  unfold bald_input_facts.member.GsymMeta.STANDALONE_FUNCTION
  called

@[returns ↓] theorem GsymMeta_MEMBER_NAMES_HOLD_AT_returns : Returns (bald_input_facts.member.GsymMeta.MEMBER_NAMES_HOLD_AT) := by
  unfold bald_input_facts.member.GsymMeta.MEMBER_NAMES_HOLD_AT
  called

@[returns ↓] theorem SymbolFeatures_Insts_CoreDefaultDefault_default_returns : Returns (bald_input_facts.symbol_features.SymbolFeatures.Insts.CoreDefaultDefault.default) := by
  unfold bald_input_facts.symbol_features.SymbolFeatures.Insts.CoreDefaultDefault.default
  called

@[returns ↓] theorem SymbolFeatures_observe_returns : ∀ x0 x1, Returns (bald_input_facts.symbol_features.SymbolFeatures.observe x0 x1) := by
  intros
  unfold bald_input_facts.symbol_features.SymbolFeatures.observe
  over i kind
  over i1 _flag
  over i2 high
  over i3 low
  over_gap high low
  through

@[returns ↓] theorem SymbolFeatures_with_tls_sections_returns : ∀ x0 x1, Returns (bald_input_facts.symbol_features.SymbolFeatures.with_tls_sections x0 x1) := by
  unfold bald_input_facts.symbol_features.SymbolFeatures.with_tls_sections
  intros
  through

@[returns ↓] theorem SymbolFeatures_with_purecode_sections_returns : ∀ x0 x1, Returns (bald_input_facts.symbol_features.SymbolFeatures.with_purecode_sections x0 x1) := by
  unfold bald_input_facts.symbol_features.SymbolFeatures.with_purecode_sections
  intros
  through

@[returns ↓] theorem SymbolFeatures_observed_ifunc_returns : ∀ x0, Returns (bald_input_facts.symbol_features.SymbolFeatures.observed_ifunc x0) := by
  unfold bald_input_facts.symbol_features.SymbolFeatures.observed_ifunc
  intros
  through

@[returns ↓] theorem Origin_Insts_CoreDefaultDefault_default_returns : Returns (bald_input_origin.Origin.Insts.CoreDefaultDefault.default) := by
  unfold bald_input_origin.Origin.Insts.CoreDefaultDefault.default
  called

@[returns ↓] theorem Origin_with_native_returns : ∀ x0 x1, Returns (bald_input_origin.Origin.with_native x0 x1) := by
  unfold bald_input_origin.Origin.with_native
  intros
  through

@[returns ↓] theorem SectionFeatures_finish_names_returns : ∀ x0 x1, Returns (bald_section_class.features.SectionFeatures.finish_names x0 x1) := by
  unfold bald_section_class.features.SectionFeatures.finish_names
  intros
  through

@[returns ↓] theorem SectionFeatures_Insts_CoreDefaultDefault_default_returns : Returns (bald_section_class.features.SectionFeatures.Insts.CoreDefaultDefault.default) := by
  unfold bald_section_class.features.SectionFeatures.Insts.CoreDefaultDefault.default
  called

@[returns ↓] theorem NameFacts_Insts_CoreDefaultDefault_default_returns : Returns (bald_section_class.features.NameFacts.Insts.CoreDefaultDefault.default) := by
  unfold bald_section_class.features.NameFacts.Insts.CoreDefaultDefault.default
  called

@[returns ↓] theorem SectionNameLength_from_validated_length_returns : ∀ x0, x0.val < 4294967295 → Returns (bald_input_types.SectionNameLength.from_validated_length x0) := by
  intro n small
  unfold bald_input_types.SectionNameLength.from_validated_length
  checked_length small

@[returns ↓] theorem SectionFeatures_observe_returns : ∀ x0 x1 x2, Returns (bald_section_class.features.SectionFeatures.observe x0 x1 x2) := by
  unfold bald_section_class.features.SectionFeatures.observe
  intros
  through

@[returns ↓] theorem NameFacts_observe_returns : ∀ x0 x1 x2, Returns (bald_section_class.features.NameFacts.observe x0 x1 x2) := by
  unfold bald_section_class.features.NameFacts.observe
  intros
  through

@[returns ↓] theorem SectionFeatures_with_gnu_names_returns : ∀ x0 x1 x2 x3, Returns (bald_section_class.features.SectionFeatures.with_gnu_names x0 x1 x2 x3) := by
  intros
  unfold bald_section_class.features.SectionFeatures.with_gnu_names
  refine step ?_ fun b _ => ?_
  · through
  over i flag
  over i1 byte
  cases ParseRun.same flag
  cases ParseRun.same byte
  refine step ?_ fun _ _ => ?_
  · called
  through

@[returns ↓] theorem SectionFeatures_note_cg_profile_returns : ∀ x0, Returns (bald_section_class.features.SectionFeatures.note_cg_profile x0) := by
  unfold bald_section_class.features.SectionFeatures.note_cg_profile
  intros
  through

@[returns ↓] theorem NameFacts_has_tls_returns : ∀ x0, Returns (bald_section_class.features.NameFacts.has_tls x0) := by
  unfold bald_section_class.features.NameFacts.has_tls
  intros
  through

@[returns ↓] theorem NameFacts_has_purecode_returns : ∀ x0, Returns (bald_section_class.features.NameFacts.has_purecode x0) := by
  unfold bald_section_class.features.NameFacts.has_purecode
  intros
  through

@[returns ↓] theorem SectionFeatures_note_ordered_relocations_returns : ∀ x0 x1, Returns (bald_section_class.features.SectionFeatures.note_ordered_relocations x0 x1) := by
  unfold bald_section_class.features.SectionFeatures.note_ordered_relocations
  intros
  through

@[returns ↓] theorem SectionFeatures_with_large_common_returns : ∀ x0 x1, Returns (bald_section_class.features.SectionFeatures.with_large_common x0 x1) := by
  unfold bald_section_class.features.SectionFeatures.with_large_common
  intros
  through

@[returns ↓] theorem NameFlags_union_returns : ∀ x0 x1, Returns (bald_section_class.features.NameFlags.union x0 x1) := by
  unfold bald_section_class.features.NameFlags.union
  intros
  through

@[returns ↓] theorem NameFlags_new_returns : ∀ x0, Returns (bald_section_class.features.NameFlags.new x0) := by
  unfold bald_section_class.features.NameFlags.new
  intros
  through

@[returns ↓] theorem NameFlags_with_crel_returns : ∀ x0 x1, Returns (bald_section_class.features.NameFlags.with_crel x0 x1) := by
  unfold bald_section_class.features.NameFlags.with_crel
  intros
  through

@[returns ↓] theorem NameFlags_with_gcc_ir_returns : ∀ x0 x1, Returns (bald_section_class.features.NameFlags.with_gcc_ir x0 x1) := by
  unfold bald_section_class.features.NameFlags.with_gcc_ir
  intros
  through

@[returns ↓] theorem NameFlags_with_gnu_warnings_returns : ∀ x0 x1, Returns (bald_section_class.features.NameFlags.with_gnu_warnings x0 x1) := by
  unfold bald_section_class.features.NameFlags.with_gnu_warnings
  intros
  through

theorem c_str_returns {names : Slice Std.U8} {off} : Returns (bald_input_name.c_str names off) := by
  unfold bald_input_name.c_str
  over start low
  cases ParseRun.same low
  split
  · exact value
  · rename_i inside
    refine step (specified (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨UScalar.cast .Usize off⟩ names (by scalar_tac)))
      fun rest _ => ?_
    obtain ⟨n,scan,fits⟩ : ∃ n, bald_input_name.nul_len rest = ok n ∧ n.val ≤ rest.val.length :=
      ⟨_,rfl,(UScalar.ofNatCore_val_eq _).trans_le List.findIdx_le_length⟩
    refine step ⟨n,scan⟩ fun m found => ?_
    rw [scan] at found
    cases ParseRun.same found
    exact specified (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨n⟩ rest fits)

theorem symbol_policy_returns {nm x} : Returns (bald_input_policy.symbol nm x) := by
  unfold bald_input_policy.symbol
  over kind _kind
  refine step (step ⟨_,rfl⟩ fun _ _ => either (fun _ => value) (fun _ => ⟨_,rfl⟩)) fun _ _ => ?_
  through

theorem message_returns {s} : Returns (bald_error.implementation.message s) := by
  unfold bald_error.implementation.message
  called

theorem context_message_returns {e s} : Returns (bald_error.implementation.anyhow_context_message e s) := by
  unfold bald_error.implementation.anyhow_context_message
  called

attribute [returns ↓] message_returns context_message_returns

theorem bad_header_returns {nm i x n} : Returns (bald_input_parse_tables.bad_section_header nm i x n) := by
  unfold bald_input_parse_tables.bad_section_header
  through

theorem cut_section_returns {nm i x n} : Returns (bald_input_parse_tables.truncated_section nm i x n) := by
  unfold bald_input_parse_tables.truncated_section
  through

theorem thin_returns {d} : Returns (bald_input_storage.is_missing_thin_member d) := by
  unfold bald_input_storage.is_missing_thin_member core.array.equality.SharedSliceArray.eq core.array.equality.SliceArray.eq
  through

theorem offload_returns {s} : Returns (bald_input_scan.gcc_offload_options s) := by
  unfold bald_input_scan.gcc_offload_options
  through

omit [Calls σ] in
theorem recorder_read_returns {c} : Returns (bald_input_cache_state.CacheRecorder.read c) := ⟨_,rfl⟩
theorem id_clone_returns {x} : Returns (bald_input_types.SectionId.Insts.CoreCloneClone.clone x) := ⟨_,rfl⟩
theorem group_clone_returns {x} : Returns (bald_input_types.ComdatGroup.Insts.CoreCloneClone.clone x) := ⟨_,rfl⟩
theorem no_names_returns : Returns (bald_input_section_classify.MeasuredNames.Insts.CoreDefaultDefault.default) := by
  unfold bald_input_section_classify.MeasuredNames.Insts.CoreDefaultDefault.default
  through

theorem usable_returns [Quiet σ] {o t} : Returns (usable_cache_key (σ := σ) o t) := by
  unfold usable_cache_key
  cases o.cache_key with
  | none => exact ⟨_,rfl⟩
  | some k =>
    simp only [core.option.Option.filter]
    through

attribute [returns ↓] bad_header_returns cut_section_returns c_str_returns symbol_policy_returns thin_returns offload_returns recorder_read_returns id_clone_returns group_clone_returns no_names_returns usable_returns

end bald_input_parse
