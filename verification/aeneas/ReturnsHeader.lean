import ReturnsFacts
import ParseHeadErrors

/-! The header parser returns. -/
open Aeneas Aeneas.Std Result ParseRun LinkBytes ParseReturns
namespace bald_input_parse
open bald_binary_read bald_elf64_view
-- Each overflow mode needs one of two tactics.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]

omit [Foreign σ] [Calls σ] in
theorem range_end_returns {d : Slice Std.U8} {off n} : Returns (range_end d off n) := by
  unfold range_end
  refine step value fun o _ => ?_
  cases o with
  | none => exact value
  | some x =>
    simp only [core.option.Option.filter,range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once]
    through

attribute [returns ↓] range_end_returns

omit [Foreign σ] [Calls σ] in
theorem range_end_inside {d : Slice Std.U8} {off n x} (h : range_end d off n = ok (some x)) : off.val ≤ x.val ∧ x.val ≤ d.val.length := by
  unfold range_end at h
  peel h with o sum
  cases o with
  | none => simp [core.option.Option.filter] at h
  | some y =>
    simp only [core.option.Option.filter,range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once] at h
    peel h with b test
    have test := same test
    subst test
    have := same h
    split at this
    · rename_i le
      cases this
      have := added sum
      exact ⟨by omega,by simpa using le⟩
    · cases this

omit [Foreign σ] [Calls σ] in
theorem slice_returns {d : Slice Std.U8} {off n} : Returns (bald_binary_read.slice d off n) := by
  unfold bald_binary_read.slice
  over o stop
  over cf go
  obtain ⟨x,rfl,rfl⟩ | ⟨rfl,rfl⟩ := tried.mp go
  · obtain ⟨a,b⟩ := range_end_inside stop
    exact step (range a b) fun _ _ => value
  · called

attribute [returns ↓] slice_returns

omit [Foreign σ] [Calls σ] in
theorem array_returns {n : Std.Usize} {d : Slice Std.U8} : Returns (core.array.TryFromSharedArraySlice.try_from n d) := by
  unfold core.array.TryFromSharedArraySlice.try_from
  split <;> exact value

omit [Foreign σ] [Calls σ] in
theorem as_option {α ε : Type} {r : core.result.Result α ε} : Returns (core.result.Result.ok r) := by
  cases r <;> exact value

attribute [returns ↓] array_returns
attribute [returns ↓] as_option

omit [Foreign σ] [Calls σ] in
theorem record_returns {n : Std.Usize} {d : Slice Std.U8} {off} : Returns (FixedRecord.at n d off) := by
  unfold FixedRecord.at FixedRecord.new
  through

attribute [returns ↓] record_returns

omit [Foreign σ] [Calls σ] in
/-- The next byte of a field. -/
theorem next_byte {n off : Std.Usize} {a : Std.Array Std.U8 n} {i : Std.Usize} {β} {k : Std.U8 → Result β} (h : off.val + i.val < n.val)
    (rest : ∀ x, Returns (k x)) :
    Returns (do let j ← off + i; let x ← Array.index_usize a j; k x) := by
  refine step (by first | exact plus (by scalar_tac) | exact value) fun j sum => ?_
  have : j.val = off.val + i.val := by sum sum under n
  exact step (ParseReturns.cell (by omega)) fun x _ => rest x

omit [Foreign σ] [Calls σ] in
/-- The same without overflow checks. -/
theorem next_byte_wrapping {n off : Std.Usize} {a : Std.Array Std.U8 n} {i : Std.Usize} {β} {k : Std.U8 → Result β}
    (h : off.val + i.val < n.val) (rest : ∀ x, Returns (k x)) :
    Returns (do let j ← lift (Std.Usize.wrapping_add off i); let x ← Array.index_usize a j; k x) := by
  refine step value fun j sum => ?_
  have : j.val = off.val + i.val := ParseRun.wrapped (m := n) sum (by omega)
  exact step (ParseReturns.cell (by omega)) fun x _ => rest x

/-- A field at a fixed place of a record returns. -/
macro "field" : tactic =>
  `(tactic| (refine ParseReturns.step (ParseReturns.cell (by scalar_tac)) fun _ _ => ?_
             repeat first | refine next_byte (by scalar_tac) fun _ => ?_ | refine next_byte_wrapping (by scalar_tac) fun _ => ?_
             exact ParseReturns.value))

omit [Foreign σ] [Calls σ] in
theorem u16_returns {n off : Std.Usize} {r : FixedRecord n} (h : off.val + 2 ≤ n.val) : Returns (FixedRecord.u16_le off r) := by
  unfold FixedRecord.u16_le
  field

omit [Foreign σ] [Calls σ] in
theorem u32_returns {n off : Std.Usize} {r : FixedRecord n} (h : off.val + 4 ≤ n.val) : Returns (FixedRecord.u32_le off r) := by
  unfold FixedRecord.u32_le FixedRecord.array4
  exact step (by field) fun _ _ => value

omit [Foreign σ] [Calls σ] in
theorem u64_returns {n off : Std.Usize} {r : FixedRecord n} (h : off.val + 8 ≤ n.val) : Returns (FixedRecord.u64_le off r) := by
  unfold FixedRecord.u64_le FixedRecord.array8
  exact step (by field) fun _ _ => value

omit [Foreign σ] [Calls σ] in
theorem u8_returns {n off : Std.Usize} {r : FixedRecord n} (h : off.val < n.val) : Returns (FixedRecord.u8 off r) := ParseReturns.cell h

macro_rules | `(tactic| called) => `(tactic| (refine u8_returns ?_; simp))
macro_rules | `(tactic| called) => `(tactic| (refine u16_returns ?_; simp))
macro_rules | `(tactic| called) => `(tactic| (refine u32_returns ?_; simp))
macro_rules | `(tactic| called) => `(tactic| (refine u64_returns ?_; simp))

omit [Foreign σ] [Calls σ] in
theorem array_end_returns {d : Slice Std.U8} {off n m} : Returns (array_end d off n m) := by
  unfold array_end
  through

attribute [returns ↓] array_end_returns

omit [Foreign σ] [Calls σ] in
theorem array_end_inside {d : Slice Std.U8} {off n m x} (h : array_end d off n m = ok (some x)) : off.val ≤ x.val ∧ x.val ≤ d.val.length := by
  unfold array_end at h
  peel h with o size
  pick h with v e
  exact range_end_inside h

omit [Foreign σ] [Calls σ] in
theorem table_returns {n : Std.Usize} {d : Slice Std.U8} {off count} : Returns (FixedRecordTable.new n d off count) := by
  unfold FixedRecordTable.new
  split
  · exact value
  over o stop
  over cf go
  obtain ⟨x,rfl,rfl⟩ | ⟨rfl,rfl⟩ := tried.mp go
  · obtain ⟨a,b⟩ := array_end_inside stop
    exact step (range a b) fun _ _ => value
  · called

attribute [returns ↓] table_returns

omit [Foreign σ] [Calls σ] in
theorem get_returns {t : FixedRecordTable 64#usize} {i : Std.Usize} (h : (i.val + 1) * 64 ≤ Std.Usize.max ∨ t.len.val ≤ i.val) :
    Returns (FixedRecordTable.get t i) := by
  unfold FixedRecordTable.get
  split
  · exact value
  · rename_i lt
    have lt : ¬t.len.val ≤ i.val := lt
    have : i.val * 64 ≤ Std.Usize.max := by omega
    exact step (by first | exact times (by simp only [Usize.max_def] at this; scalar_tac) | exact value) fun _ _ => record_returns

omit [Foreign σ] [Calls σ] in
theorem bounded_returns {d : Slice Std.U8} : Returns (nul_strings.nul_bounded d) := by
  unfold nul_strings.nul_bounded core.slice.Slice.first core.slice.Slice.last core.option.Option.is_some_and
    nul_strings.nul_bounded.closure.Insts.CoreOpsFunctionFnOnceTupleShared1U8Bool
    nul_strings.nul_bounded.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared1U8Bool
    nul_strings.nul_bounded.closure.Insts.CoreOpsFunctionFnOnceTupleShared1U8Bool.call_once
    nul_strings.nul_bounded.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared1U8Bool.call_once
  through

attribute [returns ↓] bounded_returns

omit [Foreign σ] [Calls σ] in
theorem file_range_returns {h : SectionHeader} {n} : Returns (SectionHeader.file_range h n) := by
  unfold SectionHeader.file_range SectionHeader.offset SectionHeader.size core.option.Option.filter
    SectionHeader.file_range.closure.Insts.CoreOpsFunctionFnOnceTupleShared1UsizeBool
    SectionHeader.file_range.closure.Insts.CoreOpsFunctionFnOnceTupleShared1UsizeBool.call_once
  through

attribute [returns ↓] file_range_returns

omit [Foreign σ] [Calls σ] in
theorem records_returns {d : Slice Std.U8} {off count} : Returns (section_records d off count) := by
  unfold section_records
  through

attribute [returns ↓] records_returns

omit [Foreign σ] [Calls σ] in
theorem index_returns {t : FixedRecordTable 64#usize} {n} : Returns (section_name_index t n) := by
  unfold section_name_index
  split
  · refine step (get_returns (.inl (by scalar_tac))) fun o _ => ?_
    cases o with
    | none => exact value
    | some r =>
      simp only [core.option.Option.map_or,section_name_index.closure.Insts.CoreOpsFunctionFnOnceTupleFixedRecord164Usize.call_once]
      through
  · exact value

attribute [returns ↓] index_returns

omit [Foreign σ] [Calls σ] in
/-- The names lie in the file. -/
theorem file_range_inside {h : SectionHeader} {n r} (run : SectionHeader.file_range h n = ok (some r)) :
    r.start.val ≤ r.end.val ∧ r.end.val ≤ n.val := by
  unfold SectionHeader.file_range at run
  peel run with a _a
  peel run with b _b
  peel run with c _c
  pick run with x e
  peel run with a' _a
  peel run with b' _b
  peel run with c' _c
  pick run with y e'
  peel run with o sum
  peel run with keep test
  pick run with z e''
  cases same run
  subst e''
  cases o with
  | none => simp [core.option.Option.filter] at test
  | some w =>
    simp only [core.option.Option.filter,SectionHeader.file_range.closure.Insts.CoreOpsFunctionFnOnceTupleShared1UsizeBool.call_once] at test
    peel test with b inside
    have inside := same inside
    subst inside
    have := same test
    split at this
    · rename_i le
      cases this
      have := added sum
      exact ⟨by dsimp only; omega,by simpa using le⟩
    · cases this

omit [Foreign σ] [Calls σ] in
theorem names_returns {d : Slice Std.U8} {p : Nat} {t : FixedRecordTable 64#usize} {i : Std.Usize} (at_ : TableAt d p t) :
    Returns (section_name_table d t i) := by
  unfold section_name_table
  split
  · exact value
  have room := at_.fits
  have small := d.property
  refine step (get_returns ?_) fun o got_ => ?_
  · by_cases lt : i.val < t.len.val
    · have : (i.val+1) * 64 ≤ t.len.val * 64 := Nat.mul_le_mul_right _ lt
      simp only [show (64#usize : Std.Usize).val = 64 by simp] at room
      exact .inl (by omega)
    · exact .inr (by omega)
  over n _n
  over r _r
  over cf go
  split
  · over hd _h
    over kind _k
    split
    · exact value
    over o1 found
    over r1 kept
    over cf1 go'
    split
    · rename_i val
      obtain ⟨v,rfl,e⟩ | ⟨_,_,e⟩ := branched.mp go'
      · cases e
        obtain ⟨a,b⟩ := file_range_inside (by rw [found]; exact congrArg ok (supplied kept))
        refine step (range a b) fun _ _ => ?_
        through
      · cases e
    · called
  · called

omit [Foreign σ] [Calls σ] in
theorem prefix_returns {T : Type} {s : Slice T} {e : Std.Usize} (h : e.val ≤ s.val.length) :
    Returns (core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice T) s { «end» := e }) := by
  simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index]
  split
  · exact value
  · rename_i no
    exact (no h).elim

omit [Foreign σ] [Calls σ] in
theorem equal_returns {s : Slice Std.U8} {n : Std.Usize} {a : Std.Array Std.U8 n} :
    Returns (core.array.equality.SliceArray.eq core.cmp.PartialEqU8 s a) := by
  have all : ∀ l : List (Std.U8 × Std.U8), Returns (List.allM (fun (x,y) => core.cmp.PartialEqU8.eq x y) l) := by
    intro l
    induction l with
    | nil => exact value
    | cons p l ih =>
      rw [List.allM]
      refine step value fun b _ => ?_
      cases b with
      | false => exact value
      | true => exact ih
  unfold core.array.equality.SliceArray.eq
  split
  · exact all _
  · exact value

omit [Foreign σ] [Calls σ] in
theorem unequal_returns {s : Slice Std.U8} {n : Std.Usize} {a : Std.Array Std.U8 n} :
    Returns (core.array.equality.SliceArray.ne core.cmp.PartialEqU8 s a) := by
  unfold core.array.equality.SliceArray.ne
  exact step equal_returns fun _ _ => value

attribute [returns ↓] equal_returns unequal_returns
macro_rules | `(tactic| called) => `(tactic| (refine prefix_returns ?_; scalar_tac))

end bald_input_parse
