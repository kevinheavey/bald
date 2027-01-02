import ReturnsRelocations
import ReturnsCopies
import ReaderErrors
import ClassRefuses

/-! A step of the loop over the sections in `classify_range` returns. -/
open Aeneas Aeneas.Std Result ControlFlow ParseRun ParseReturns
namespace bald_input_parse
open bald_elf_abi (Shdr)
open bald_input_section_classify
open bald_section_class (SectionClass)
open core.slice.iter (IterMut)
open core.iter.adapters.enumerate (Enumerate IteratorEnumerate.next_mut)
variable {σ : Type} [Foreign σ] [Calls σ]

theorem display_returns {T : Type} {i : core.fmt.Display T} {x} : Returns (core.fmt.rt.Argument.new_display i x) := ⟨_,rfl⟩
theorem arguments_returns {n m : Std.Usize} {a : Std.Array Std.U8 n} {b : Std.Array core.fmt.rt.Argument m} : Returns (core.fmt.Arguments.new a b) := ⟨_,rfl⟩
theorem format_returns {a} : Returns (alloc.fmt.format a) := ⟨_,rfl⟩
theorem used_returns {T : Type} {x : T} : Returns (core.hint.must_use x) := ⟨_,rfl⟩

attribute [returns ↓] display_returns arguments_returns format_returns used_returns

/-- The bit of an allocated section. -/
def Allocated (c : Std.U8) : Prop := c &&& SectionClass.ALLOC ≠ 0#u8

omit [Foreign σ] [Calls σ] in
theorem Allocated.or {c w : Std.U8} (h : Allocated c) : Allocated (c ||| w) := by
  unfold Allocated at *
  rw [show SectionClass.ALLOC = 1#u8 by simp [SectionClass.ALLOC]] at *
  intro zero
  refine h ?_
  have := congrArg UScalar.bv zero
  have e : (c &&& 1#u8).bv = 0#8 := by
    have : (c.bv ||| w.bv) &&& 1#8 = 0#8 := this
    show c.bv &&& 1#8 = 0#8
    rw [BitVec.and_comm,BitVec.and_or_distrib_left,BitVec.or_eq_zero_iff] at this
    rw [BitVec.and_comm]
    exact this.1
  exact (UScalar.eq_equiv_bv_eq _ _).mpr e

theorem of_allocated {x : Shdr} : Every (SectionClass.of x) fun c => Loaded x → Allocated c := by
  unfold SectionClass.of
  refine .step fun i flag => .step fun m masked => ?_
  refine .next (Q := fun c => Loaded x → Allocated c) ?_ fun c has => ?_
  · refine .either (fun _ => .value fun _ => by simp [Allocated,SectionClass.ALLOC]) fun no => .value fun l => (not_loaded flag masked no l).elim
  repeat' first
    | with_reducible refine Every.value ?_
    | (with_reducible_and_instances refine Every.next (Q := fun c : Std.U8 => Loaded x → Allocated c) ?_ fun _ _ => ?_)
    | with_reducible_and_instances refine Every.step fun _ _ => ?_
    | with_reducible_and_instances refine Every.either (fun _ => ?_) (fun _ => ?_)
  all_goals first
    | exact .value fun l => (‹Loaded x → Allocated _› l).or
    | assumption
    | exact fun l => (‹Loaded x → Allocated _› l).or

theorem dotted_returns {a b} : Returns (bald_section_class.dotted a b) := by
  unfold bald_section_class.dotted
  through

attribute [returns ↓] dotted_returns

theorem pinned_name_returns {a} : Returns (bald_section_class.pinned_name a) := by
  unfold bald_section_class.pinned_name
  through

theorem unlinked_returns {a x} : Returns (bald_section_class.unlinked_patchable_entries a x) := by
  unfold bald_section_class.unlinked_patchable_entries
  through

attribute [returns ↓] pinned_name_returns unlinked_returns

theorem first_test_returns {a : Option Std.U8} {b} :
    Returns (core.cmp.PartialEq.ne.trait_default (core.cmp.PartialEqOption (core.cmp.PartialEqShared core.cmp.PartialEqU8)) a (some b)) := by
  unfold core.cmp.PartialEq.ne.trait_default
  exact step byte_test_returns fun _ _ => value

attribute [returns ↓] first_test_returns

theorem pinned_returns {a x} : Returns (bald_section_class.is_pinned a x) := by
  unfold bald_section_class.is_pinned
  through

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- The name of an allocated section can be marked as an ordinary one. -/
theorem plain_name_returns {c} (h : Allocated c) : Returns (SectionClass.with_plain_gc_name c) := by
  have yes : SectionClass.alloc c = ok true := by
    unfold SectionClass.alloc
    simpa [Allocated,lift] using h
  unfold SectionClass.with_plain_gc_name
  first
    | (rw [yes]
       refine step value fun b e => ?_
       cases same e
       refine step ?_ fun _ _ => by through
       show Returns (massert _)
       unfold massert
       exact value)
    | through

theorem alloc_returns {c} : Returns (SectionClass.alloc c) := by unfold SectionClass.alloc; through
theorem copied_returns {c} : Returns (SectionClass.copied c) := by unfold SectionClass.copied; through

attribute [returns ↓] pinned_returns alloc_returns copied_returns

theorem gc_source_returns {c} : Returns (SectionClass.gc_source c) := by unfold SectionClass.gc_source; through

attribute [returns ↓] gc_source_returns

/-- A search for an element of a list, such as one word among others. -/
theorem any_m_returns {α : Type} {f : α → Result Bool} (h : ∀ x, Returns (f x)) : ∀ l : List α, Returns (List.anyM f l) := by
  intro l
  induction l with
  | nil => exact value
  | cons x l ih =>
    rw [List.anyM]
    refine step (h x) fun b _ => ?_
    cases b with
    | true => exact value
    | false => exact ih

theorem contains_returns' {s : Slice Std.U32} {x} : Returns (core.slice.Slice.contains core.cmp.PartialEqU32 s x) :=
  any_m_returns (fun _ => ⟨_,rfl⟩) _

theorem prefix_any_returns {it a} : Returns (core.slice.iter.IteratorSliceIter.any
    bald_section_class.features.NameFlags.gc_metadata_name.closure.Insts.CoreOpsFunctionFnMutTupleShared1Shared2SliceU8Bool it a) := by
  refine ParseReturns.any fun p x => ?_
  show Returns (bald_section_class.features.NameFlags.gc_metadata_name.closure.Insts.CoreOpsFunctionFnMutTupleShared1Shared2SliceU8Bool.call_mut p x)
  unfold bald_section_class.features.NameFlags.gc_metadata_name.closure.Insts.CoreOpsFunctionFnMutTupleShared1Shared2SliceU8Bool.call_mut
  through

attribute [returns ↓] contains_returns' prefix_any_returns

theorem frame_name_returns {a lld} : Returns (bald_section_class.is_eh_frame a lld) := by
  unfold bald_section_class.is_eh_frame
  through

attribute [returns ↓] frame_name_returns

theorem with_name_returns {c a x lld} : Returns (SectionClass.with_gc_name_for c a x lld) := by
  unfold SectionClass.with_gc_name_for
  through
theorem candidate_returns {c x} : Returns (SectionClass.gc_candidate c x) := by unfold SectionClass.gc_candidate; through
theorem unknown_returns {k f l} : Returns (bald_section_class.unknown_input_type k f l) := by unfold bald_section_class.unknown_input_type; through
theorem plain_returns {h} : Returns (bald_section_hints.is_plain h) := by unfold bald_section_hints.is_plain; through
theorem metadata_name_returns {a k} : Returns (bald_section_class.features.NameFlags.gc_metadata_name a k) := by
  unfold bald_section_class.features.NameFlags.gc_metadata_name; through
  all_goals
    exfalso
    have size := congrArg UScalar.val ‹Slice.len a = _›
    first
      | (cases same ‹lift (Array.to_slice (Array.make 17#usize [46#u8,103#u8,99#u8,99#u8,_,_,_,_,_,_,_,_,_,_,_,_,_] _)) = ok _›
         exact ‹¬(_ ∧ _)› ⟨by simp at size ⊢; omega,by simp⟩)
      | (cases same ‹lift (Array.to_slice (Array.make 10#usize _ _)) = ok _›
         exact ‹¬(_ ∧ _)› ⟨by simp at size ⊢; omega,by simp⟩)
      | (cases same ‹lift (Array.to_slice (Array.make 9#usize _ _)) = ok _›
         exact ‹¬(_ ∧ _)› ⟨by simp at size ⊢; omega,by simp⟩)

attribute [returns ↓] with_name_returns candidate_returns unknown_returns plain_returns metadata_name_returns

theorem note_metadata_returns {n a k} : Returns (bald_section_class.features.NameFlags.note_gc_metadata n a k) := by
  unfold bald_section_class.features.NameFlags.note_gc_metadata; through
theorem note_ctf_returns {n b} : Returns (bald_section_class.features.NameFlags.note_ctf n b) := by
  unfold bald_section_class.features.NameFlags.note_ctf; through

attribute [returns ↓] note_metadata_returns note_ctf_returns

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem length_get_returns {l} : Returns (bald_input_types.SectionNameLength.get l) := by
  unfold bald_input_types.SectionNameLength.get
  refine either (fun _ => value) fun no => ?_
  refine step ?_ fun _ _ => by through
  first
    | exact ParseReturns.minus (by scalar_tac)
    | exact value

attribute [returns ↓] length_get_returns

/-- The measured name of a section, or what stands at its place. -/
theorem measured_name_returns [Quiet σ] {c} : Returns (classify_range.closure.Insts.CoreOpsFunctionFnTupleShared3SliceU8.call c ()) := by
  unfold classify_range.closure.Insts.CoreOpsFunctionFnTupleShared3SliceU8.call
  obtain ⟨s,l,names⟩ := c
  refine step value fun start _ => ?_
  refine step length_get_returns fun o _ => ?_
  refine step ?_ fun o1 _ => ?_
  · cases o with
    | none => exact ⟨_,rfl⟩
    | some n =>
      show Returns (classify_range.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionShared7SliceU8.call_once (names,start) n)
      unfold classify_range.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionShared7SliceU8.call_once
      show Returns (do
        let o ← lift (Usize.checked_add start n)
        let cf ← core.option.Try.branch o
        match cf with
        | .Continue val => core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) names { start, «end» := val }
        | .Break left => core.option.FromResidual.from_residual (Slice Std.U8) left)
      through
  · cases o1 with
    | some x => exact ⟨_,rfl⟩
    | none =>
      show Returns (classify_range.closure.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared7SliceU8.call_once (names,s) ())
      unfold classify_range.closure.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared7SliceU8.call_once
      exact c_str_returns

/-- A binary search returns if the comparison does. -/
theorem search_returns {F T : Type} {cmp : core.ops.function.FnMut F T Ordering} {s : Slice T} (h : ∀ f x, Returns (cmp.call_mut f x)) :
    ∀ (size : Nat) {f base bound}, Returns (core.slice.Slice.binary_search_by.search cmp s f base size bound) := by
  intro size
  induction size using Nat.strongRecOn with
  | _ size ih =>
    intro f base bound
    rw [core.slice.Slice.binary_search_by.search]
    split
    · exact step (h _ _) fun p _ => by obtain ⟨_,_⟩ := p; exact ih _ (by omega)
    · split
      · exact step (h _ _) fun p _ => by obtain ⟨o,_⟩ := p; cases o <;> exact value
      · exact value

omit [Calls σ] in
theorem later_search_returns {s : Slice (bald_input_relocations.lazy.LazyRelocations (σ := σ))} {i} : Returns (core.slice.Slice.binary_search_by_key
    classify_range.closure_2.Insts.CoreOpsFunctionFnMutTupleShared3LazyRelocationsU32 core.cmp.OrdU32 s i ()) :=
  search_returns (fun f x => by
    refine step (m := classify_range.closure_2.Insts.CoreOpsFunctionFnMutTupleShared3LazyRelocationsU32.call_mut f x) ?_ fun _ _ => step ⟨_,rfl⟩ fun _ _ => value
    unfold classify_range.closure_2.Insts.CoreOpsFunctionFnMutTupleShared3LazyRelocationsU32.call_mut
      bald_input_relocations.lazy.LazyRelocations.impl.target
    through) _

theorem rows_empty_returns {r} : Returns (bald_reloc_records.Relocations.is_empty r) := by
  unfold bald_reloc_records.Relocations.is_empty
  exact step len_yields.returns fun _ _ => value

attribute [returns ↓] later_search_returns rows_empty_returns measured_name_returns

theorem is_ok_returns {T E : Type} {r : core.result.Result T E} : Returns (core.result.Result.is_ok r) := by
  cases r <;> exact ⟨_,rfl⟩

theorem plain_flags_returns : Returns bald_section_hints.PLAIN_FLAGS := by
  unfold bald_section_hints.PLAIN_FLAGS bald_elf_types.SHF_WRITE
  through

theorem info_link_returns : Returns bald_elf_types.SHF_INFO_LINK := by
  unfold bald_elf_types.SHF_INFO_LINK; a_bit

theorem number_test_returns {a : Option Std.Usize} {b} : Returns (core.option.PartialEqOption.eq core.cmp.PartialEqUsize a (some b)) := by
  cases a <;> exact ⟨_,rfl⟩

attribute [returns ↓] is_ok_returns plain_flags_returns info_link_returns number_test_returns

theorem cut_name_returns {o : Option (Slice Std.U8)} {n} : Returns (core.option.Option.and_then
    classify_range.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared3SliceU8OptionShared4SliceU8 o n) := by
  cases o with
  | none => exact ⟨_,rfl⟩
  | some x =>
    show Returns (classify_range.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared3SliceU8OptionShared4SliceU8.call_once n x)
    unfold classify_range.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared3SliceU8OptionShared4SliceU8.call_once
    through

theorem front_returns {s : Slice Std.U8} {r} : Returns (core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s r) := by
  simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeToUsizeSlice.get]
  split <;> exact value

attribute [returns ↓] cut_name_returns front_returns

/-- What the loop needs so that it does not leave a table. -/
structure Fits (relas : bald_input_relocations.RelaTables) (hinter : Option (Bool × (Shdr → Slice Std.U8 → Std.U16 → Str → Bool → Result Std.U32)))
    (sections : Slice Shdr) (lengths : Slice bald_input_types.SectionNameLength) (first n : Nat) (hints : Slice Std.U32) : Prop where
  tables : ∀ i : Std.Usize, i.val < sections.val.length → Returns (bald_input_relocations.RelaTables.get relas i)
  hint : ∀ p, hinter = some p → n ≤ hints.val.length ∧ ∀ a b c d e, Returns (p.2 a b c d e)
  placed : first + n ≤ sections.val.length
  named : lengths.val.length = sections.val.length

set_option maxHeartbeats 8000000 in
/-- A step of the loop returns. -/
theorem range_step_returns [Quiet σ] {a b c slots tables e compact lz first nm sections names lengths hinter hints sum n} {it : Enumerate (IterMut SectionClass)} {back}
    (size : it.iter.slice.val.length = n) (at_ : it.count.val = it.iter.i) (fits : Fits ⟨slots,tables,e,compact⟩ hinter sections lengths first.val n hints)
    (links : it.iter.i < n → sum.link_order_sections.val.length < Std.Usize.max) :
    Returns (classify_range_loop.body (σ := σ) a b c slots tables e compact lz first nm sections names lengths it back hinter hints sum) := by
  unfold classify_range_loop.body
  have few := it.iter.slice.property
  refine step (slot_returns fun _ => by omega) fun p took => ?_
  obtain ⟨o,it',restore⟩ := p
  obtain ⟨_,_,rfl | ⟨x,rfl,lt,_,_⟩⟩ := class_step size took
  · exact value
  dsimp only [Std.uncurry]
  have f1 := fits.placed
  have f2 := fits.named
  have top := sections.property
  refine Yields.returns (P := fun _ => True) ?_
  refine Yields.next (by sums (show first.val + it.count.val ≤ _ by omega)) fun index _ is => ?_
  have inside : index.val < sections.val.length := by omega
  refine Yields.step (slot_there inside) fun shdr _ => ?_
  refine Yields.step (slot_there (by omega)) fun length _ => ?_
  have get := fits.tables index inside
  have push {v : alloc.vec.Vec Std.U32} {x} (h : v = sum.link_order_sections) : Returns (alloc.vec.Vec.push v x) := by
    subst h; exact (push_yields (links lt)).returns
  have write (p) (has : hinter = some p) {w} : Returns (Slice.update hints it.count w) := store_returns (by have := (fits.hint p has).1; omega)
  have guess (p) (has : hinter = some p) {a b c d e} : Returns (p.2 a b c d e) := (fits.hint p has).2 a b c d e
  have mark (p) (has : hinter = some p) : Returns (Slice.index_mut_usize hints it.count) := by
    unfold Slice.index_mut_usize
    exact step (slot_there (by have := (fits.hint p has).1; omega)) fun _ _ => value
  have marked {c i m} (made : SectionClass.of shdr = ok c) (flag : bald_elf_types.SHF_ALLOC = ok i) (masked : lift (shdr.sh_flags &&& i) = ok m)
      (yes : (m != 0#u64) = true) : Returns (SectionClass.with_plain_gc_name c) := plain_name_returns (of_allocated _ made (loaded_yes flag masked yes))
  repeat' first
    | with_reducible refine Yields.value ?_
    | ((with_reducible_and_instances refine Yields.next (Q := fun r : Summary × Enumerate (IterMut SectionClass) × Back =>
          r.1.link_order_sections = sum.link_order_sections) ?_ fun _ _ _ => ?_))
    | ((with_reducible_and_instances refine Yields.next (Q := fun r : Summary × Back => r.1.link_order_sections = sum.link_order_sections) ?_ fun _ _ _ => ?_))
    | ((with_reducible_and_instances refine Yields.next (Q := fun r : Summary => r.link_order_sections = sum.link_order_sections) ?_ fun _ _ _ => ?_))
    | ((with_reducible_and_instances refine Yields.step ?_ fun _ _ => ?_)
       focus first
         | (with_reducible exact lift_returns)
         | (simp only [returns]; done)
         | (with_reducible exact ParseReturns.value)
         | exact measured_name_returns
         | exact mark _ rfl
         | exact step front_returns fun o _ => by
             cases o with
             | none => exact value
             | some _ => exact step (guess _ rfl) fun _ _ => write _ rfl
         | exact guess _ rfl
         | exact marked ‹_› ‹_› ‹_› ‹_›
         | exact step value fun _ _ => step (push ‹_›) fun _ _ => value
         | exact step candidate_returns fun _ _ => either (fun _ => step measured_name_returns fun _ _ => with_name_returns) fun _ => value
         | called
         | (through; done))
    | with_reducible_and_instances refine Yields.either (fun _ => ?_) (fun _ => ?_)
    | dsimp only [Aeneas.Std.uncurry]
    | split
  all_goals first
    | exact ‹Summary.link_order_sections _ = _›

end bald_input_parse
