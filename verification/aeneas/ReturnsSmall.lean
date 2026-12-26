import ReturnsSections
import NamesHashed

/-! Small functions of the object parser return: the search for `@`, the second symbol table, the classes of a version script,
the tables of a relink cache and the string tables of stabs. -/
open Aeneas Aeneas.Std Result ControlFlow ParseRun ParseReturns
namespace bald_input_parse
open bald_elf_abi (Shdr Sym)
open bald_section_class (SectionClass)
open core.iter.adapters.enumerate (Enumerate)
-- Each overflow mode needs one of two tactics.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ] [Quiet σ]

omit [Foreign σ] [Calls σ] [Quiet σ] in
theorem lookup_returns {keys t off} : Returns (bald_input_name.c_str_hash2 keys t off) := by
  obtain ⟨found,route,confirm,run,_⟩ := lookup_ok keys t off
  exact ⟨_,run⟩

/-- One step over the numbered elements of a slice. -/
theorem numbered_yields {T : Type} {l : Slice T} {k it} (at_ : Before l k it) :
    Yields (core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter T) it) fun r =>
      (r.1 = none ∧ l.val.length ≤ k) ∨ ∃ i x, r.1 = some (i,x) ∧ i.val = k ∧ l.val[k]? = some x ∧ Before l (k+1) r.2 := by
  obtain ⟨⟨o,it'⟩,run⟩ := next_returns at_
  exact ⟨_,run,next_ok at_ run⟩

/-- A loop over the numbered elements of a slice. The invariant may name the element that comes next. -/
theorem counted_loop {T S α : Type} {l : Slice T} {P : α → Prop} {Inv : Nat → S → Prop}
    {body : Enumerate (core.slice.iter.Iter T) × S → Result (ControlFlow (Enumerate (core.slice.iter.Iter T) × S) α)}
    (goes : ∀ k it s, k ≤ l.val.length → Before l k it → Inv k s → Yields (body (it,s)) fun r => match r with
      | .cont y => Before l (k+1) y.1 ∧ k < l.val.length ∧ Inv (k+1) y.2
      | .done z => P z) {it s} (first : Before l 0 it) (start : Inv 0 s) : Yields (loop body (it,s)) P := by
  refine Yields.loops (fun x => ∃ k, k ≤ l.val.length ∧ Before l k x.1 ∧ Inv k x.2) (fun x => l.val.length - x.1.count.val) ?_ _ ⟨0,Nat.zero_le _,first,start⟩
  rintro ⟨it,s⟩ ⟨k,le,at_,inv⟩
  obtain ⟨r,run,is⟩ := goes k it s le at_ inv
  refine ⟨r,run,?_⟩
  cases r with
  | done z => exact is
  | cont y =>
    obtain ⟨next,lt,inv⟩ := is
    refine ⟨⟨k+1,lt,next,inv⟩,?_⟩
    have := at_.2
    have := next.2
    dsimp only at *
    omega

/-- A loop over the numbered elements of a slice. -/
theorem numbered_loop {T S α : Type} {l : Slice T} {P : α → Prop} {Inv : S → Prop}
    {body : Enumerate (core.slice.iter.Iter T) × S → Result (ControlFlow (Enumerate (core.slice.iter.Iter T) × S) α)}
    (goes : ∀ k it s, k ≤ l.val.length → Before l k it → Inv s → Yields (body (it,s)) fun r => match r with
      | .cont y => Before l (k+1) y.1 ∧ k < l.val.length ∧ Inv y.2
      | .done z => P z) {it s} (first : Before l 0 it) (start : Inv s) : Yields (loop body (it,s)) P :=
  counted_loop (Inv := fun _ => Inv) goes first start

omit [Foreign σ] [Calls σ] [Quiet σ] in
theorem slice64_returns {d : Slice Std.U8} {a b} : Returns (bald_binary_read.slice_u64 d a b) := by
  unfold bald_binary_read.slice_u64
  through

attribute [returns ↓] slice64_returns

omit [Foreign σ] [Calls σ] [Quiet σ] in
theorem entry_yields (w : bald_reloc_wire.Wire) : Yields (bald_reloc_wire.Wire.entry_size w) fun n => 0 < n.val := by
  unfold bald_reloc_wire.Wire.entry_size
  cases w <;> exact ⟨_,rfl,by decide⟩

omit [Foreign σ] [Calls σ] [Quiet σ] in
/-- A test that returns for every item has an answer for every item. -/
theorem answers {P Item : Type} {f : P → Item → Result Bool} {p : P} (h : ∀ x, Returns (f p x)) : ∃ g : Item → Bool, ∀ x, f p x = ok (g x) :=
  ⟨fun x => (h x).choose,fun x => (h x).choose_spec⟩

/-- The search for `@` returns, also in parallel. -/
theorem has_version_returns {par s} : Returns (bald_input_parse_tables.has_version (σ := σ) par s) := by
  have test (x : Slice Std.U8) : Returns (bald_input_parse_tables.has_version.closure.Insts.CoreOpsFunctionFnTupleShared2SliceU8Bool.call (σ := σ) () x) := by
    unfold bald_input_parse_tables.has_version.closure.Insts.CoreOpsFunctionFnTupleShared2SliceU8Bool.call
    through
  unfold bald_input_parse_tables.has_version
  refine step (specified (p := fun n => 0 < n.val) (by unfold bald_input_parse_tables.VERSION_SEARCH; step*)) fun n size => ?_
  refine either (fun _ => test _) fun _ => ?_
  have pos : 0 < n.val := by
    have spec : bald_input_parse_tables.VERSION_SEARCH ⦃ n => 0 < n.val ⦄ := by unfold bald_input_parse_tables.VERSION_SEARCH; step*
    rw [size] at spec
    simpa using spec
  refine step ⟨_,ParLaws.chunks_ok par s pos⟩ fun c cut => ?_
  cases same ((ParLaws.chunks_ok par s pos).symm.trans cut)
  obtain ⟨g,all⟩ := answers test
  exact ⟨_,ParLaws.any_ok () (ParLaws.gives_chunks par s n) fun x _ => all x⟩

omit [Calls σ] [Quiet σ] in
theorem ifuncs_returns {st s} : Returns (bald_input_storage.LinkStorage.note_ifunc_definitions (σ := σ) st s) := by
  unfold bald_input_storage.LinkStorage.note_ifunc_definitions
  refine step (by called) fun _ _ => either (fun _ => value) fun _ => step ⟨_,rfl⟩ fun it _ => step (any fun p x => ?_) fun r _ => ?_
  · dsimp only [bald_input_storage.LinkStorage.note_ifunc_definitions.closure.Insts.CoreOpsFunctionFnMutTupleShared2SymBool]
    unfold bald_input_storage.LinkStorage.note_ifunc_definitions.closure.Insts.CoreOpsFunctionFnMutTupleShared2SymBool.call_mut
      bald_input_storage.LinkStorage.note_ifunc_definitions.closure.Insts.CoreOpsFunctionFnTupleShared2SymBool.call
    through
  · through

omit [Calls σ] [Quiet σ] in
/-- Other threads can set the flag for indirect functions while this file is parsed, so two reads of it can differ. That changes nothing here: a call with one value
of the flag gives what a call with the other value gives. -/
theorem noted_any {s s' : bald_input_storage.LinkStorage (σ := σ)} : s.note_ifunc_definition = s'.note_ifunc_definition := by
  obtain ⟨_,a⟩ := note_ifunc_returns (s := s)
  obtain ⟨_,b⟩ := note_ifunc_returns (s := s')
  rw [a,b]

omit [Calls σ] [Quiet σ] in
theorem ifuncs_any {st s s'} : bald_input_storage.LinkStorage.note_ifunc_definitions (σ := σ) st s = bald_input_storage.LinkStorage.note_ifunc_definitions s' s := by
  obtain ⟨_,a⟩ := ifuncs_returns (st := st) (s := s)
  obtain ⟨_,b⟩ := ifuncs_returns (st := s') (s := s)
  rw [a,b]

#print axioms noted_any
#print axioms ifuncs_any

theorem lookup_cache_returns {c h t k} : Returns (lookup_cache (σ := σ) c h t k) := by
  unfold lookup_cache
  through

theorem record_tables_returns {a b c d e f} : Returns (record_tables (σ := σ) a b c d e f) := by
  unfold record_tables
  through

omit [Foreign σ] [Calls σ] [Quiet σ] in
theorem some_and_returns {α F : Type} {inst : core.ops.function.FnOnce F α Bool} {o : Option α} {f} (h : ∀ x, Returns (inst.call_once f x)) :
    Returns (core.option.Option.is_some_and inst o f) := by
  cases o with
  | none => exact value
  | some x => exact h x

omit [Foreign σ] [Calls σ] [Quiet σ] in
theorem and_then_returns {α β F : Type} {inst : core.ops.function.FnOnce F α (Option β)} {o : Option α} {f} (h : ∀ x, Returns (inst.call_once f x)) :
    Returns (core.option.Option.and_then inst o f) := by
  cases o with
  | none => exact value
  | some x => exact h x

omit [Foreign σ] [Calls σ] [Quiet σ] in
theorem stabs_yields {classes headers names} : Yields (SectionClass.mark_stabstr classes headers names) fun r =>
    r.2.val.length = classes.val.length := by
  unfold SectionClass.mark_stabstr
  known
  known
  unfold SectionClass.mark_stabstr_loop
  refine numbered_loop (l := headers) (Inv := fun s : Slice SectionClass × Std.U64 => s.1.val.length = classes.val.length) ?_ ⟨rfl,rfl⟩ rfl
  rintro k it ⟨cs,bytes⟩ le at_ size
  dsimp only at size ⊢
  unfold SectionClass.mark_stabstr_loop.body
  refine Yields.next (numbered_yields at_) fun r _ is => ?_
  obtain ⟨o,it'⟩ := r
  obtain ⟨rfl,_⟩ | ⟨i,x,rfl,pos,here,at'⟩ := is
  · exact Yields.value size
  have lt := (List.getElem?_eq_some_iff.mp here).1
  dsimp only
  yields
  · refine Yields.step (some_and_returns fun _ => ?_) fun b _ => Yields.either (fun _ => ?_) fun _ => Yields.value ⟨at',lt,size⟩
    · dsimp only [SectionClass.mark_stabstr.closure.Insts.CoreOpsFunctionFnOnceTupleShared3SliceU8Bool]
      unfold SectionClass.mark_stabstr.closure.Insts.CoreOpsFunctionFnOnceTupleShared3SliceU8Bool.call_once
      exact step ⟨_,rfl⟩ fun _ _ => starts_returns
    · unfold core.slice.Slice.get_mut
      simp only [core.slice.index.Usize.get_mut]
      refine Yields.step value fun r e => ?_
      cases same e
      cases cs[i]? with
      | none => exact by yields; exact ⟨at',lt,by simpa [Slice.set_opt] using size⟩
      | some c => exact by yields; exact ⟨at',lt,by simpa [Slice.set_opt] using size⟩
  · exact ⟨at',lt,size⟩

theorem version_codes_returns {st t m} : Returns (version_codes (σ := σ) st t m) := by
  unfold version_codes
  refine either (fun _ => value) fun _ => ?_
  obtain ⟨o,run⟩ := Quiet.classifier (σ := σ) st
  simp only [run,Std.bind_ok]
  cases o with
  | none => exact value
  | some classify =>
    dsimp only
    refine step ⟨_,rfl⟩ fun first min_ => ?_
    refine step ?_ fun globals _ => ?_
    · cases same min_
      have small : (core.cmp.impls.OrdUsize.min t.first_global t.symbols.len).val ≤ t.symbols.val.length := by
        unfold core.cmp.impls.OrdUsize.min
        split <;> scalar_tac
      simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index]
      split
      · exact value
      · rename_i no
        exact (no (by simp)).elim
    refine step ⟨_,rfl⟩ fun _ _ => either (fun _ => value) fun _ => either (fun _ => value) fun same_ => ?_
    refine step ⟨_,rfl⟩ fun codes made => step ⟨_,rfl⟩ fun it0 a => step ⟨_,rfl⟩ fun it b => ?_
    cases same a
    cases same b
    have size : codes.val.length = globals.val.length := by
      unfold bald_input_storage.LinkStorage.slice_zeroed at made
      rw [← same made]
      simp
    unfold version_codes_loop
    refine (numbered_loop (l := globals) (P := fun _ => True) (Inv := fun s : Slice Std.U32 => s.val.length = globals.val.length) ?_ ⟨rfl,rfl⟩ size).returns
    rintro k it cs le at_ size
    unfold version_codes_loop.body
    refine Yields.next (numbered_yields at_) fun r _ is => ?_
    obtain ⟨o,it'⟩ := r
    obtain ⟨rfl,_⟩ | ⟨i,x,rfl,pos,here,at'⟩ := is
    · exact Yields.value trivial
    have lt := (List.getElem?_eq_some_iff.mp here).1
    dsimp only [Std.uncurry]
    have meta_ : i.val < m.val.length := by
      have : m.val.length = globals.val.length := by simpa using same_
      omega
    refine Yields.either (fun _ => Yields.value ⟨at',lt,size⟩) fun _ => Yields.step (slot_there meta_) fun gm _ => ?_
    refine Yields.either (fun _ => Yields.value ⟨at',lt,size⟩) fun _ => Yields.step ⟨_,rfl⟩ fun len _ => Yields.step ⟨_,rfl⟩ fun first _ => ?_
    refine Yields.step (by called) fun _ _ => Yields.step (and_then_returns fun _ => ?_) fun o _ => ?_
    · dsimp only [version_codes.closure.Insts.CoreOpsFunctionFnOnceTupleShared1SliceU8OptionShared2SliceU8]
      unfold version_codes.closure.Insts.CoreOpsFunctionFnOnceTupleShared1SliceU8OptionShared2SliceU8.call_once
      through
    cases o with
    | none => exact Yields.value ⟨at',lt,size⟩
    | some found =>
      refine Yields.step (by called) fun code _ => ?_
      obtain ⟨cs',put,is'⟩ := Straight.result (Slice.update_spec cs i code (by simpa [size,pos] using lt))
      exact Yields.step ⟨cs',put⟩ fun cs1 again => Yields.value ⟨at',lt,by cases same (put.symm.trans again); simpa [is'] using size⟩

omit [Foreign σ] [Calls σ] [Quiet σ] in
theorem repeats_returns {d l o i} : Returns (bald_input_relocations.repeats_symbol_table d l o i) := by
  unfold bald_input_relocations.repeats_symbol_table
  through
  · exact and_then_returns fun _ => ⟨_,rfl⟩
  · exact slice64_returns
  · refine some_and_returns fun _ => ?_
    dsimp only [bald_input_relocations.repeats_symbol_table.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU8Bool]
    unfold bald_input_relocations.repeats_symbol_table.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU8Bool.call_once
    refine step slice64_returns fun o _ => ?_
    unfold core.option.PartialEqOption.eq
    cases o with
    | none => exact value
    | some x =>
      show Returns (core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 _ _)
      rw [core.slice.cmp.PartialEqSlice.eq_u8]
      exact value

omit [Foreign σ] [Calls σ] [Quiet σ] in
theorem stabs_returns {c h n} : Returns (SectionClass.mark_stabstr c h n) := stabs_yields.returns

attribute [returns ↓] stabs_returns has_version_returns ifuncs_returns lookup_cache_returns record_tables_returns version_codes_returns repeats_returns

end bald_input_parse
