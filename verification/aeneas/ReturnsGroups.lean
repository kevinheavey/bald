import ReturnsNames

/-! Reading the section groups returns. -/
open Aeneas Aeneas.Std Result ControlFlow ParseRun LinkBytes ParseReturns
namespace bald_input_parse
open bald_elf_abi (Shdr Sym)
open bald_input_facts.member (GsymMeta)
open bald_input_types (SectionId ComdatGroup ComdatGroupId)
open bald_input_parse_tables bald_input_parse_groups
-- Each overflow mode needs one of two tactics, and only one mode needs the bounds.
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]

omit [Foreign σ] [Calls σ] in
theorem quarter_returns {a : Std.U64} : Returns (a / 4#u64) := by
  obtain ⟨r,run,_⟩ := UScalar.div_spec a (y := 4#u64) (by decide)
  exact ⟨r,run⟩

omit [Foreign σ] [Calls σ] in
theorem bytes_returns {d : Slice Std.U8} {off n} : Returns (group_bytes d off n) := by
  unfold group_bytes
  over a _a
  over b _b
  over cf go
  obtain ⟨x,rfl,rfl⟩ | ⟨rfl,rfl⟩ := tried.mp go
  case inr => called
  over o stop
  over cf go
  obtain ⟨z,rfl,rfl⟩ | ⟨rfl,rfl⟩ := tried.mp go
  case inr => called
  obtain ⟨le,top⟩ := array_end_inside stop
  exact step (range le top) fun _ _ => value

attribute [returns ↓] quarter_returns iter_returns bytes_returns

omit [Foreign σ] [Calls σ] in
/-- The test for a missing member needs at least one section. -/
theorem missing_returns {l : Slice Std.U32} {n : Std.Usize} (some_ : 1 ≤ n.val) : Returns (missing_member l n) := by
  unfold missing_member
  refine step value fun it into => ?_
  unfold missing_member_loop
  refine looped (fun _ => True) (fun it => it.slice.val.length - it.i) ?_ ?_ _ trivial
  · intro it _
    unfold missing_member_loop.body
    refine step iter_returns fun r _ => ?_
    obtain ⟨o,it'⟩ := r
    cases o with
    | none => exact value
    | some x =>
      refine step value fun _ _ => step value fun _ _ => ?_
      refine step (by first | exact minus (by simpa using some_) | exact value) fun _ _ => ?_
      exact either (fun _ => value) (fun _ => value)
  · intro it y _ run
    unfold missing_member_loop.body at run
    peel run with r step_
    obtain ⟨o,it'⟩ := r
    obtain ⟨rfl,_⟩ | ⟨x,rfl,here,rfl⟩ := take_ok step_
    · cases same run
    peel run with a _a
    peel run with b _b
    peel run with c _c
    obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run
    · cases same run
    · cases same run
      have := (List.getElem?_eq_some_iff.mp here).1
      exact ⟨trivial,by dsimp only; omega⟩

variable [Quiet σ]

theorem hashed_returns {keys} {names : Slice Std.U8} {off} (h : off.val < names.val.length) :
    Returns (hashed keys names off) := by
  unfold hashed
  refine step lookup_returns fun r _ => ?_
  obtain ⟨n,a,b⟩ := r
  exact step value fun _ _ => value

omit [Quiet σ] in
omit [Calls σ] in
theorem known_returns {o : Object (σ := σ)} {n i start} (globals : o.symbols.symbols.val.length ≤ o.symbols.first_global.val + o.globals.val.length)
    (inside : i.val < o.symbols.symbols.val.length) :
    Returns (known_signature o n i start) := by
  have kept {m : GsymMeta} : Returns (do
      let o1 ← core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) o.symbols.strtab { start }
      let cf ← core.option.Try.branch o1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let i ← lift (UScalar.cast .Usize m.len)
        core.bool.Bool.then_some (i <= Slice.len val) m
      | core.ops.control_flow.ControlFlow.Break left => core.option.FromResidual.from_residual GsymMeta left) := by
    unfold core.bool.Bool.then_some
    through
  unfold known_signature
  refine step ?_ fun c _ => ?_
  · unfold core.option.Option.and_then
    simp only [known_signature.closure.Insts.CoreOpsFunctionFnOnceTupleShared3SliceGsymMetaOptionGsymMeta.call_once]
    split
    · exact value
    · exact step get_slot_returns fun _ _ => value
  cases c with
  | some row => exact kept
  | none =>
    refine either (fun le => ?_) (fun _ => value)
    have le : o.symbols.first_global.val ≤ i.val := le
    refine step (by first | exact minus le | exact value) fun k less => ?_
    have k_ : k.val = i.val - o.symbols.first_global.val := by diff less using le
    exact step (slot_there (by omega)) fun _ _ => kept

omit [Calls σ] [Quiet σ] in
theorem signature_returns {o : Object (σ := σ)} {n i} (globals : o.symbols.symbols.val.length ≤ o.symbols.first_global.val + o.globals.val.length)
    (names : ∀ x ∈ o.headers.sections.val, x.sh_name.val < o.headers.shstrtab.val.length) : Returns (signature (σ := σ) o n i) := by
  unfold signature
  refine either (fun _ => by through) (fun lt => ?_)
  have lt : i.val < o.symbols.symbols.val.length := Nat.lt_of_not_le lt
  refine step (slot_there lt) fun x _ => ?_
  refine step value fun start cast => ?_
  cases same cast
  refine either (fun _ => by through) (fun there => ?_)
  have there : (UScalar.cast .Usize x.st_name : Std.Usize).val < o.symbols.strtab.val.length := Nat.lt_of_not_le there
  have here : x.st_name.val < o.symbols.strtab.val.length := by rwa [widened] at there
  have own := hashed_returns (keys := o.keys) here
  refine step (known_returns globals lt) fun r _ => ?_
  cases r with
  | some m => exact value
  | none =>
    refine step value fun _ _ => ?_
    refine either (fun _ => ?_) (fun _ => step own fun _ _ => value)
    refine step (slot_there there) fun _ _ => ?_
    split
    · refine step (either (fun _ => get_slot_returns) (fun _ => value)) fun _ _ => ?_
      refine step value fun _ _ => ?_
      refine step ?_ fun _ _ => ?_
      · unfold core.option.Option.map_or
        split <;> exact value
      refine step get_slot_returns fun o1 got_ => ?_
      cases o1 with
      | none => exact step own fun _ _ => value
      | some y => exact step (hashed_returns (names y (List.mem_of_getElem? (got got_).symm))) fun _ _ => value
    · exact step own fun _ _ => value

/-- The words of a group are in the buffer, if it has a copy. -/
def Held (kept : Slice Std.U32) (x : Shdr) (p : Place) : Prop := ∀ start, p.copy = some start → start.val + x.sh_size.val/4 ≤ kept.val.length

theorem words_returns {o : Object (σ := σ)} {x p kept} (held : Held kept x p) : Returns (group_words (σ := σ) o x p kept) := by
  unfold group_words
  refine step quarter_returns fun q quot => ?_
  have quot := quotient quot
  refine step value fun n cast => ?_
  cases same cast
  cases c : p.copy with
  | none =>
    refine step aligned_returns fun r _ => ?_
    cases r with
    | Ok _ => exact value
    | Err _ => through
  | some start =>
    have fits := held start c
    have room := kept.property
    have count : (UScalar.cast .Usize q : Std.Usize).val = x.sh_size.val/4 := by rw [narrowed (by omega),quot]
    refine step (by first | exact plus (by rw [count]; scalar_tac) | exact value) fun z sum => ?_
    have sum : z.val = start.val + x.sh_size.val/4 := by
      rw [← count]
      first
      | exact ParseRun.plus sum
      | exact ParseRun.wrapped (m := kept.len) sum (by rw [count]; exact fits)
    exact step (range (by dsimp only; omega) (by dsimp only; omega)) fun _ _ => value

omit [Calls σ] [Quiet σ] in
theorem group_check_returns {nm : Str} {i : Std.Usize} {a b : Std.U64} {o : Option Std.U32} : Returns (bald_input_groups.check nm i (a,b) o) := by
  unfold bald_input_groups.check bald_input_groups.check.closure.Insts.CoreOpsFunctionFnTupleStringResultTupleError.call
  dsimp only
  refine either (fun _ => by through) (fun _ => ?_)
  obtain ⟨m,eq⟩ := specified (UScalar.rem_spec b (y := 4#u64) (by decide))
  refine step ⟨m,eq⟩ fun _ _ => either (fun _ => by through) (fun _ => ?_)
  cases o with
  | none => through
  | some v => dsimp only; split <;> through

theorem read_returns {o : Object (σ := σ)} {n p kept x} (globals : o.symbols.symbols.val.length ≤ o.symbols.first_global.val + o.globals.val.length)
    (names : ∀ x ∈ o.headers.sections.val, x.sh_name.val < o.headers.shstrtab.val.length)
    {lld : Bool} (mode : bald_input_storage.LinkStorage.lld_input_validation (σ := σ) o.storage = ok lld)
    (here : o.headers.sections.val[p.section.val]? = some x) (held : Held kept x p) : Returns (read_group (σ := σ) o n p kept) := by
  obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp here
  unfold read_group
  refine step value fun i number_ => ?_
  have number_ := number_ok number_
  refine step (slot_there (by omega)) fun x' at_ => ?_
  have at_ := at_ok at_
  rw [number_,here] at at_
  cases at_
  refine step (words_returns held) fun r _ => ?_
  refine step branch fun cf _ => ?_
  cases cf with
  | Break _ => through
  | Continue w =>
    refine step ⟨_,mode⟩ fun b _ => ?_
    refine either (fun _ => ?_) (fun _ => ?_)
    on_goal 1 =>
      refine step value fun _ _ => step value fun _ _ => step group_check_returns fun _ _ => step branch fun cf _ => ?_
      cases cf with
      | Break _ => through
      | Continue _ => ?_
    all_goals
      refine step (by unfold core.slice.Slice.split_first; split <;> exact value) fun o1 _ => ?_
      cases o1 with
      | none => through
      | some q =>
        obtain ⟨flags,members⟩ := q
        refine step (missing_returns (by simp; omega)) fun _ _ => ?_
        refine either (fun _ => by through) (fun _ => ?_)
        refine step value fun _ _ => step (signature_returns globals names) fun r _ => step branch fun cf _ => ?_
        cases cf with
        | Break _ => through
        | Continue m =>
          refine step (Quiet.cast_ids _) fun _ _ => step value fun _ _ => ?_
          refine step (by first | exact minus (by simp [bald_input_types.NAME_SHARDS]) | exact value) fun _ _ => ?_
          exact step value fun _ _ => step value fun _ _ => step value fun _ _ => value

#print axioms signature_returns
end bald_input_parse
