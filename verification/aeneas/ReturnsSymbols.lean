import ReturnsPolicy

/-! The symbol tables: every step returns. -/
open Aeneas Aeneas.Std Result ControlFlow ParseRun LinkBytes ParseReturns
namespace bald_input_parse
open bald_elf_abi (Shdr Sym)
open bald_input_parse_tables
-- Each overflow mode needs one of two tactics.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]

omit [Foreign σ] [Calls σ] in
theorem binding_returns {s : Sym} : Returns (bald_elf_abi.Sym.binding s) := by
  unfold bald_elf_abi.Sym.binding
  exact ⟨_,by first | exact Straight.shr _ _ (by decide) | rfl⟩

omit [Foreign σ] [Calls σ] in
theorem kind_of_returns {s : Sym} : Returns (bald_elf_abi.Sym.sym_type s) := value

attribute [returns ↓] binding_returns kind_of_returns

omit [Foreign σ] [Calls σ] in
theorem large_returns {r : SymbolRules} {s} : Returns (SymbolRules.large_common r s) := by
  unfold SymbolRules.large_common
  through

omit [Foreign σ] [Calls σ] in
theorem misplaced_returns {lld} {r : SymbolRules} {i s} : Returns (SymbolRules.misplaced lld r i s) := by
  unfold SymbolRules.misplaced
  through

attribute [returns ↓] large_returns misplaced_returns

omit [Foreign σ] [Calls σ] in
theorem local_returns {r : SymbolRules} {i s} : Returns (SymbolRules.local_common r i s) := by
  unfold SymbolRules.local_common
  through

omit [Foreign σ] [Calls σ] in
theorem outside_returns {r : SymbolRules} {i s} : Returns (SymbolRules.outside r i s) := by
  unfold SymbolRules.outside core.option.Option.is_none_or
  simp only [SymbolRules.outside.closure.Insts.CoreOpsFunctionFnOnceTupleShared3U32Bool.call_once]
  through

attribute [returns ↓] local_returns outside_returns

variable [Quiet σ]

theorem facts_returns {r : SymbolRules} {i s} {f : SymbolFacts} (inside : s.st_name.val < r.strtab.val.length) :
    Returns (SymbolRules.note r i s f) := by
  unfold SymbolRules.note
  through
  all_goals exact names_merge_bytes_returns _ _ _ _ (Nat.le_of_lt inside)

theorem policy_returns_ {nm : Str} {x : Sym} : Returns (bald_input_policy.symbol nm x) := by
  unfold bald_input_policy.symbol
  refine step binding_returns fun b _ => ?_
  refine step (by unfold core.ops.range.Range.contains; exact step ⟨_,rfl⟩ fun _ _ => either (fun _ => value) fun _ => ⟨_,rfl⟩) fun _ _ => ?_
  refine either (fun _ => by through) fun _ => either (fun _ => ?_) fun _ => value
  exact step ⟨_,rfl⟩ fun _ _ => either (fun _ => by through) fun _ => by through

omit [Foreign σ] [Calls σ] in
theorem address_limit : bald_input_types.symbol_flags.SMALL_ADDRESS_LIMIT = ok 0x7f000000#u64 := by
  rw [bald_input_types.symbol_flags.SMALL_ADDRESS_LIMIT,
    show 1#u64 <<< 31#i32 = ok 0x80000000#u64 by rfl,Aeneas.Std.bind_ok,
    show 16#u64 <<< 20#i32 = ok 0x1000000#u64 by rfl,Aeneas.Std.bind_ok]
  rfl

omit [Foreign σ] [Calls σ] in
private theorem ordinary_returns {r : SymbolRules} {i s} : Returns (SymbolRules.ordinary r i s) := by
  rw [SymbolRules.ordinary,address_limit]
  through

theorem check_returns {lld} {r : SymbolRules} {nm i s} {f : SymbolFacts} : Returns (SymbolRules.check lld r nm i s f) := by
  unfold SymbolRules.check
  refine step ordinary_returns fun yes run => ?_
  refine either (fun eq => ?_) (fun _ => ?_)
  · subst yes
    have inside := (ordinary_symbol run).2.2
    through
    all_goals exact names_merge_bytes_returns _ _ _ _ inside.le
  unfold SymbolRules.check_special
  refine either (fun _ => ?_) (fun _ => ?_)
  on_goal 1 =>
    refine step policy_returns_ fun _ _ => step branch fun cf _ => ?_
    cases cf with
    | Break _ => through
    | Continue _ => ?_
  all_goals
    over a _a
    over b _b
    refine either (fun _ => by through) (fun _ => ?_)
    refine step value fun _ cast => ?_
    refine either (fun _ => by through) (fun inside => ?_)
    have inside : s.st_name.val < r.strtab.val.length := by
      rw [← same cast] at inside
      have : ¬r.strtab.len.val ≤ (UScalar.cast .Usize s.st_name : Std.Usize).val := inside
      rw [widened] at this
      exact Nat.lt_of_not_le this
    over c _c
    refine either (fun _ => by through) (fun _ => ?_)
    over e _e
    refine either (fun _ => by through) (fun _ => ?_)
    exact step (facts_returns inside) fun _ _ => value

theorem symbol_names_returns {nm : Str} {hs : Headers} {i} : Returns (symbol_names nm hs i) := by
  unfold symbol_names bald_input_decompress.section_data bald_elf_string_table.validate_elf_string_table
  through
  rename_i out
  exact slot_there (Nat.lt_of_not_le out)

theorem indices_context_returns {nm : Str} {e} :
    Returns (extended_indices.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once nm e) := by
  unfold extended_indices.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once
  through

theorem symbols_context_returns {lld} {nm : Str} {e} :
    Returns (parse_symbol_tables.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once lld nm e) := by
  unfold parse_symbol_tables.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once
  through

attribute [returns ↓] indices_context_returns symbols_context_returns symbol_names_returns

theorem indices_returns {storage} {nm : Str} {hs : Headers} {x n} : Returns (extended_indices (σ := σ) storage nm hs x n) := by
  unfold extended_indices
  through

attribute [returns ↓] indices_returns

omit [Calls σ] [Quiet σ] in
theorem renumber_returns {storage} {l : Slice Sym} {a b} : Returns (bald_input_parse_tables.normalize.normalize_index (σ := σ) storage l a b) := by
  unfold bald_input_parse_tables.normalize.normalize_index
  over so _s
  refine step value fun i iter => ?_
  cases same iter
  refine step value fun mp made => ?_
  cases same made
  have run := mapped_all (fn := bald_input_parse_tables.normalize.normalize_index.closure.Insts.CoreOpsFunctionFnMutTupleShared1SymSym)
    (f := (a,b)) (g := fun s => if s.st_shndx = a then {s with st_shndx := b} else s) (by
      intro x
      show (if x.st_shndx = a then ok (_,_) else ok (_,_)) = _
      split <;> rfl)
    (core.iter.traits.iterator.Iterator.Yields.ofSlice l 0)
  obtain ⟨w,eq,_⟩ := run.collect (by simp)
  exact step ⟨w,eq⟩ fun _ _ => step value fun _ _ => value

omit [Calls σ] [Quiet σ] in
theorem commons_returns {storage} {l : Slice Sym} : Returns (bald_input_parse_tables.normalize.normalize_large_commons (σ := σ) storage l) := renumber_returns

attribute [returns ↓] renumber_returns commons_returns

omit [Calls σ] [Quiet σ] in
/-- The loop over the symbols returns. Both copies of it have this form. -/
theorem symbols_returns {β : Type} {l : Slice Sym} {body : _ → Result (ControlFlow (_ × SymbolFacts) β)}
    (runs : ∀ it f k, Before l k it → Returns (body (it,f)))
    (goes : ∀ it f k y, Before l k it → body (it,f) = ok (.cont y) → k < l.val.length ∧ Before l (k+1) y.1) {it f} (at_ : Before l 0 it) :
    Returns (loop body (it,f)) := by
  refine looped (fun a => ∃ k, Before l k a.1) (fun a => l.val.length - a.1.iter.i) ?_ ?_ _ ⟨0,at_⟩
  · rintro ⟨it,f⟩ ⟨k,at_⟩
    exact runs it f k at_
  · rintro ⟨it,f⟩ y ⟨k,at_⟩ run
    obtain ⟨lt,at'⟩ := goes it f k y at_ run
    refine ⟨⟨k+1,at'⟩,?_⟩
    dsimp only at at_ ⊢
    rw [at_.1,at'.1]
    dsimp only
    omega

theorem first_loop_returns {lld} {nm : Str} {l : Slice Sym} {it names ext f first n m bits} (at_ : Before l 0 it) :
    Returns (parse_symbol_tables_loop0 (σ := σ) lld it nm names ext f first n m bits) := by
  unfold parse_symbol_tables_loop0
  refine symbols_returns (l := l) ?_ ?_ at_
  · intro it f k at_
    dsimp only
    unfold parse_symbol_tables_loop0.body
    refine step (next_returns at_) fun r _ => ?_
    obtain ⟨o,it'⟩ := r
    cases o with
    | none => exact value
    | some p =>
      obtain ⟨i,x⟩ := p
      refine step check_returns fun r _ => ?_
      obtain ⟨r,f'⟩ := r
      refine step branch fun cf _ => ?_
      cases cf <;> through
  · intro it f k y at_ run
    dsimp only at run
    unfold parse_symbol_tables_loop0.body at run
    peel run with r step_
    obtain ⟨o,it'⟩ := r
    obtain ⟨rfl,_⟩ | ⟨i,x,rfl,_,here,at'⟩ := next_ok at_ step_
    · cases same run
    peel run with r _c
    obtain ⟨r,f'⟩ := r
    peel run with cf _g
    cases cf with
    | Continue _ =>
      cases same run
      exact ⟨(List.getElem?_eq_some_iff.mp here).1,at'⟩
    | Break _ =>
      peel run with r1 _r
      cases same run

theorem second_loop_returns {lld} {nm : Str} {l : Slice Sym} {it names ext f first n m bits} (at_ : Before l 0 it) :
    Returns (parse_symbol_tables_loop1 (σ := σ) lld it nm names ext f first n m bits) := first_loop_returns at_

theorem facts_default_returns : Returns (SymbolFacts.Insts.CoreDefaultDefault.default) := by
  unfold SymbolFacts.Insts.CoreDefaultDefault.default
  through

omit [Quiet σ] in
theorem rows_returns (layouts : Layouts σ) {a b : Std.U64} {n} (size : core.mem.size_of (σ := σ) Sym = ok n)
    (wide : lift (UScalar.cast .U64 n) = ok b) : Returns (a / b) := by
  have : b.val ≠ 0 := by
    rw [← same wide,widened64,layouts.sym.size n size]
    omega
  obtain ⟨r,run,_⟩ := UScalar.div_spec a this
  exact ⟨r,run⟩

omit [Calls σ] [Quiet σ] in
theorem table_there {l : Slice Shdr} {scan : SectionScan} {i} (seen : Seen l.val l.val.length scan) (some_ : scan.symtab = some i) :
    Returns (Slice.index_usize l i) := slot_there (seen.table i some_).1

omit [Calls σ] [Quiet σ] in
theorem extra_there {l : Slice Shdr} {scan : SectionScan} {i n} (seen : Seen l.val l.val.length scan)
    (some_ : scan.shndx_ext = some (i,n)) : Returns (Slice.index_usize l i) := slot_there (seen.extra i n some_).1

theorem first_loop_after {lld} {nm : Str} {l : Slice Sym} {i it names ext f first n m bits} (a : core.slice.Slice.iter l = ok i)
    (b : core.iter.traits.iterator.Iterator.enumerate.trait_default (core.iter.traits.iterator.IteratorSliceIter Sym) i = ok it) :
    Returns (parse_symbol_tables_loop0 (σ := σ) lld it nm names ext f first n m bits) := by
  cases same a
  cases same b
  exact first_loop_returns ⟨rfl,rfl⟩

theorem second_loop_after {lld} {nm : Str} {l : Slice Sym} {i it names ext f first n m bits} (a : core.slice.Slice.iter l = ok i)
    (b : core.iter.traits.iterator.Iterator.enumerate.trait_default (core.iter.traits.iterator.IteratorSliceIter Sym) i = ok it) :
    Returns (parse_symbol_tables_loop1 (σ := σ) lld it nm names ext f first n m bits) := first_loop_after a b

local macro_rules | `(tactic| called) => `(tactic| exact rows_returns ‹Layouts _› (by assumption) (by assumption))
local macro_rules | `(tactic| called) => `(tactic| exact table_there (by assumption) (by assumption))
local macro_rules | `(tactic| called) => `(tactic| exact extra_there (by assumption) (by assumption))
local macro_rules | `(tactic| called) => `(tactic| exact first_loop_after (by assumption) (by assumption))
local macro_rules | `(tactic| called) => `(tactic| exact second_loop_after (by assumption) (by assumption))

omit [Foreign σ] [Calls σ] [Quiet σ] in
/-- The first row of a table that is not empty. -/
theorem first_row_returns {T : Type} {s : Slice T} {b} (h : core.slice.Slice.is_empty s = ok b) (no : ¬b = true) :
    Returns (Slice.index_usize s 0#usize) := by
  refine slot_there ?_
  have := same h
  rw [← this] at no
  have : s.val.length ≠ 0 := fun e => no (by simpa using List.eq_nil_of_length_eq_zero e)
  simp only [show (0#usize : Std.Usize).val = 0 by simp]
  omega

local macro_rules | `(tactic| called) => `(tactic| exact first_row_returns (by assumption) (by assumption))
attribute [returns ↓] facts_default_returns

omit [Quiet σ] in
theorem unchanged_returns {storage} {l : Slice Sym} {s} (none_ : bald_byte_search.find (σ := σ) 64#u8 s = ok none) :
    Returns (bald_input_parse_tables.normalize.lld_reference_names (σ := σ) storage l s) := ⟨_,unchanged none_⟩

omit [Foreign σ] [Calls σ] [Quiet σ] in
theorem no_names {s : Slice Std.U8} (h : lift (Std.Array.empty Std.U8).to_slice = ok s) : s.val = [] := by cases same h; rfl

omit [Quiet σ] in
theorem Unversioned.read {nm : Str} {hs : Headers} (h : Unversioned (σ := σ) nm hs) {i r s} (run : symbol_names nm hs i = ok r)
    (go : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue s)) : bald_byte_search.find (σ := σ) 64#u8 s = ok none := by
  obtain ⟨v,rfl,e⟩ | ⟨_,_,no⟩ := branched.mp go
  · cases e; exact h _ (.inr ⟨i,run⟩)
  · cases no

set_option maxHeartbeats 4000000 in
theorem symbol_tables_returns (layouts : Layouts σ) {par storage} {nm : Str} {hs : Headers} {scan : SectionScan} {ready}
    {lld : Bool} (named : lld = true → Unversioned (σ := σ) nm hs) (seen : Seen hs.sections.val hs.sections.val.length scan) :
    Returns (symbol_tables (σ := σ) par storage nm hs scan lld ready) := by
  unfold symbol_tables
  suffices Returns (parse_symbol_tables (σ := σ) lld par storage nm hs scan ready) by
    cases lld
    · exact either (fun no => by cases no) fun _ => this
    · exact either (fun _ => this) fun no => (no rfl).elim
  unfold parse_symbol_tables
  through
  -- What only LLD's mode does.
  all_goals first
    | exact unchanged_returns ((named ‹_›).read ‹symbol_names _ _ _ = ok _› ‹_›)
    | exact unchanged_returns (named ‹_› _ (.inl (no_names ‹_›)))


end bald_input_parse
