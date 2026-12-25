import Straight
import WindowGaps
import LeFields
import OutputPatchValidate

/-! What the checks of a patch plan accept for one section, and the operation that they make of it. Each function
either refuses, or returns exactly the operation described here, for sections, files and plans of any size. -/
open Aeneas Aeneas.Std Result ControlFlow bald_output_patch_validate WindowGaps
open core.iter.traits.iterator
namespace PlanSections
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- A check that ends without a panic, and what holds of the value if it accepts. -/
def Checks {α ε : Type} (run : Result (core.result.Result α ε)) (accepts : Prop) (is : α → Prop) : Prop :=
  (accepts ∧ ∃ x, run = ok (.Ok x) ∧ is x) ∨ (¬ accepts ∧ ∃ e, run = ok (.Err e))

/-- A range of `len` from `start` ends in front of `limit`. -/
theorem end_exact (start len limit : Std.Usize) (label : Str) :
    Checks (checked_end start len limit label) (start.val + len.val ≤ limit.val) fun e => e.val = start.val + len.val := by
  unfold checked_end Checks
  have spec := Usize.checked_add_bv_spec start len
  have top := limit.hBounds
  cases h : Usize.checked_add start len with
  | none =>
    rw [h] at spec
    refine .inr ⟨by scalar_tac,(),?_⟩
    simp [lift,h,core.option.Option.filter,core.option.Option.Insts.AnyhowContextTNever.with_context]
  | some e =>
    rw [h] at spec
    by_cases le : start.val + len.val ≤ limit.val
    · refine .inl ⟨le,e,?_,by scalar_tac⟩
      have : e.val ≤ limit.val := by simp only at spec; omega
      simp [lift,h,core.option.Option.filter,core.option.Option.Insts.AnyhowContextTNever.with_context,
        checked_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once,this]
    · refine .inr ⟨le,(),?_⟩
      have : ¬ e.val ≤ limit.val := by simp only at spec; omega
      simp [lift,h,core.option.Option.filter,core.option.Option.Insts.AnyhowContextTNever.with_context,
        checked_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once,this]

/-- The input bytes of a section. -/
theorem input_exact (data : Slice Std.U8) (start len : Std.Usize) (label : Str) :
    Checks (input_range data start len label) (start.val + len.val ≤ data.val.length)
      fun s => s.val = (data.val.drop start.val).take len.val := by
  unfold input_range
  rcases end_exact start len (Slice.len data) label with ⟨le,e,run,is⟩ | ⟨no,e,run⟩
  · refine .inl ⟨by simpa using le,?_⟩
    obtain ⟨s,cut,sv,_⟩ := Straight.result (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨start,e⟩ data
      (by change start.val ≤ e.val; omega) (by change e.val ≤ data.val.length; simp at le; omega))
    refine ⟨s,?_,?_⟩
    · simp [run,core.result.Result.Insts.CoreOpsTry.branch,core.slice.index.Slice.index,cut]
    · simp only [sv,List.slice,is]; congr 1; omega
  · exact .inr ⟨by simpa using no,(),by simp [run,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]⟩

/-- A file offset or a size that fits an address of the host. -/
theorem host (x : Std.U64) :
    (∃ y : Std.Usize, core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from x = ok (.Ok y) ∧ y.val = x.val) ∨
    (Std.Usize.max < x.val ∧ ∃ e, core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from x = ok (.Err e)) := by
  obtain ⟨r,run,small,big⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec x)
  by_cases h : x.val ≤ Std.Usize.max
  · obtain ⟨y,rfl,is⟩ := small h; exact .inl ⟨y,run,is⟩
  · exact .inr ⟨by omega,_,(big (by omega)) ▸ run⟩

theorem len_exact (r : ValidatedRange) (le : r.start.val ≤ r.end.val) :
    ∃ n, ValidatedRange.len r = ok n ∧ n.val = r.end.val - r.start.val := by
  obtain ⟨n,run,wrapped,is⟩ := Straight.minusSize r.end r.start le
  exact ⟨n,by unfold ValidatedRange.len; first | exact run | exact congrArg ok wrapped,is⟩

/-- The place of a section of the same size. A section without a place in the output has no operation. -/
theorem output_exact (offset size : Std.U64) (limit : Std.Usize) :
    Checks (section_output (some offset) size limit) (offset.val + size.val ≤ limit.val)
      fun r => ∃ o, r = some o ∧ o.start.val = offset.val ∧ o.end.val = offset.val + size.val := by
  have top := limit.hBounds
  unfold section_output
  rcases host offset with ⟨a,ra,ea⟩ | ⟨big,e,ra⟩
  · rcases host size with ⟨n,rn,en⟩ | ⟨big,e,rn⟩
    · rcases end_exact a n limit (toStr "patch output range") with ⟨le,x,rx,ex⟩ | ⟨no,x,rx⟩
      · exact .inl ⟨by omega,some ⟨a,x⟩,by simp [ra,rn,rx,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch],_,rfl,ea,by simp only; omega⟩
      · exact .inr ⟨by omega,(),by simp [ra,rn,rx,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]⟩
    · refine .inr ⟨by scalar_tac,(),?_⟩
      simp [ra,rn,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
          section_output.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError.call_once,
          bald_error.implementation.integer_context,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · refine .inr ⟨by scalar_tac,(),?_⟩
    simp [ra,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
          section_output.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError.call_once,
          bald_error.implementation.integer_context,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- What a check does with the numbers that it reads, apart from its messages. -/
macro "reads" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bald_error.implementation.integer_context,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,$xs,*] <;> try first | rfl | exact (Straight.pass rfl _).trans rfl)

/-- The slot of a section of the same size: its own bytes, and room that it had before. -/
theorem slot_exact (o : ValidatedRange) (zero_to : Std.U64) (limit : Std.Usize) (le : o.start.val ≤ o.end.val) (top : o.end.val ≤ limit.val) :
    Checks (section_slot o zero_to limit) (o.start.val + zero_to.val ≤ limit.val)
      fun s => s.start = o.start ∧ s.end.val = max o.end.val (o.start.val + zero_to.val) := by
  have small := limit.hBounds
  obtain ⟨n,rn,en⟩ := len_exact o le
  unfold section_slot
  rcases host zero_to with ⟨z,rz,ez⟩ | ⟨big,e,rz⟩
  · have m : (core.cmp.impls.OrdUsize.max n z).val = max n.val z.val := by
      unfold core.cmp.impls.OrdUsize.max; split <;> scalar_tac
    rcases end_exact o.start (core.cmp.impls.OrdUsize.max n z) limit (toStr "patch slot range") with ⟨le',x,rx,ex⟩ | ⟨no,x,rx⟩
    · exact .inl ⟨by omega,{ o with «end» := x },by reads [rz,rn,rx,lift],rfl,by simp only; omega⟩
    · exact .inr ⟨by omega,(),by reads [rz,rn,rx,lift]⟩
  · exact .inr ⟨by scalar_tac,(),by
      reads [rz,section_slot.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError.call_once]⟩

/-- A field that is written as a whole: one to eight bytes of the file. -/
theorem repair_exact (w : bald_input_cache_patch.FieldWrite) (limit : Std.Usize) :
    Checks (field_repair w limit) (1 ≤ w.width.val ∧ w.width.val ≤ 8 ∧ w.output_offset.val + w.width.val ≤ limit.val)
      fun f => f.output.start.val = w.output_offset.val ∧ f.output.end.val = w.output_offset.val + w.width.val ∧
        f.bytes = core.num.U64.to_le_bytes w.value := by
  have small := limit.hBounds
  unfold field_repair
  have ew : (core.convert.num.FromUsizeU8.from w.width).val = w.width.val := by simp
  generalize core.convert.num.FromUsizeU8.from w.width = n at ew
  by_cases ok_ : 1 ≤ w.width.val ∧ w.width.val ≤ 8
  · have a : n.val ≠ 0 := by omega
    have b : n.val ≤ 8 := by omega
    rcases host w.output_offset with ⟨s,rs,es⟩ | ⟨big,e,rs⟩
    · rcases end_exact s n limit (toStr "field repair range") with ⟨le,x,rx,ex⟩ | ⟨no,x,rx⟩
      · exact .inl ⟨by omega,⟨⟨s,x⟩,core.num.U64.to_le_bytes w.value⟩,by
          reads [lift,a,b,rs,rx,anyhow.__private.not,Bool.Insts.Anyhow__privateNotBool.not],es,by simp only; omega,rfl⟩
      · exact .inr ⟨by omega,(),by reads [lift,a,b,rs,rx,anyhow.__private.not,Bool.Insts.Anyhow__privateNotBool.not]⟩
    · exact .inr ⟨by scalar_tac,(),by
        reads [lift,a,b,rs,anyhow.__private.not,Bool.Insts.Anyhow__privateNotBool.not,
          field_repair.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError.call_once]⟩
  · refine .inr ⟨fun h => ok_ ⟨h.1,h.2.1⟩,(),?_⟩
    by_cases z : n = 0#usize
    · reads [lift,z,anyhow.__private.not,Bool.Insts.Anyhow__privateNotBool.not,core.fmt.Arguments.from_str,anyhow.__private.format_err]
    · have a : (n != 0#usize) = true := by simp [z]
      have b : ¬ n.val ≤ 8 := by
        have : n.val ≠ 0 := fun h => z (UScalar.eq_of_val_eq (by simpa using h))
        omega
      reads [lift,a,b,anyhow.__private.not,Bool.Insts.Anyhow__privateNotBool.not,core.fmt.Arguments.from_str,anyhow.__private.format_err]

/-! ### A section of the same size -/

abbrev View := bald_input_patch_spans.union.WindowView
def num (w : bald_input_patch_spans.PatchWindow) : Nat × Nat := (w.start.val,w.end.val)

/-- The windows that a view gives, by index. -/
def Shows (v : View) (l : Windows) : Prop :=
  (∃ n, bald_input_patch_spans.union.WindowView.len v = ok n ∧ n.val = l.length) ∧
  ∀ i : Std.Usize, ∃ o, bald_input_patch_spans.union.WindowView.get v i = ok o ∧ o.map num = l[i.val]?

abbrev call := bald_input_patch_spans.union.WindowView.iter.closure.Insts.CoreOpsFunctionFnMutTupleUsizePatchWindow
abbrev walks := IteratorMap (IteratorRange core.iter.range.StepUsize) call

theorem walk {v : View} {l : Windows} (h : Shows v l) :
    ∃ it ws, bald_input_patch_spans.union.WindowView.iter v = ok it ∧ walks.Yields it ws ∧ ws.map num = l := by
  obtain ⟨n,len,all⟩ := h.1
  have gives : Gives call v num l := by
    intro i x
    obtain ⟨o,run,is⟩ := h.2 i
    rw [List.getElem?_eq_getElem x] at is
    obtain ⟨w,rfl,e⟩ := Option.map_eq_some_iff.mp is
    exact ⟨w,(Straight.pass run _).trans (Straight.pass (x := w) rfl _),e⟩
  obtain ⟨ws,run,are⟩ := listed gives n all
  exact ⟨_,ws,(Straight.pass len _).trans rfl,run,are⟩

/-- The walk over the windows accepts exactly those that are in order, apart and inside of the section. -/
theorem windows_exact (o : ValidatedRange) (le : o.start.val ≤ o.end.val) {it} {ws : List bald_input_patch_spans.PatchWindow}
    (run : walks.Yields it ws) (at_ : Std.Usize) (fit : at_.val ≤ o.end.val - o.start.val) :
    ∃ b, window_patch_loop it o at_ = ok b ∧ (b = true ↔ Ordered (o.end.val - o.start.val) at_.val (ws.map num)) := by
  obtain ⟨n,rn,en⟩ := len_exact o le
  unfold window_patch_loop
  induction run generalizing at_ with
  | @nil s t stop =>
    refine ⟨true,?_,by simpa [Ordered] using fit⟩
    rw [loop.eq_def]
    simp only [window_patch_loop.body]
    rw [show core.iter.adapters.map.Map.next _ _ s = ok (none,t) from stop]; simp
  | @cons s t w ws step _ ih =>
    have one : window_patch_loop.body o s at_ = (if w.start < at_ then ok (done false) else if w.end < w.start then ok (done false)
        else do let i ← ValidatedRange.len o; if w.end > i then ok (done false) else ok (cont (t,w.end))) := by
      unfold window_patch_loop.body
      exact (Straight.pass step _).trans rfl
    rw [loop.eq_def]
    simp only [one,List.map_cons,Ordered,num]
    have small (x y : Std.Usize) : (x < y) = (x.val < y.val) := rfl
    by_cases a : w.start.val < at_.val
    · exact ⟨false,by simp only [small,a,ite_true,bind_ok],by simp; intro h; omega⟩
    · by_cases b : w.end.val < w.start.val
      · exact ⟨false,by simp only [small,a,b,ite_true,ite_false,bind_ok],by simp; intro _ h; omega⟩
      · by_cases c : n.val < w.end.val
        · refine ⟨false,by simp only [small,GT.gt,a,b,rn,c,ite_true,ite_false,bind_ok],by
            simp; intro _ _ h; have := ordered_le h; omega⟩
        · obtain ⟨r,go,is⟩ := ih w.end (by omega)
          refine ⟨r,by simp only [small,GT.gt,a,b,rn,c,ite_false,bind_ok]; exact go,?_⟩
          rw [is]
          exact ⟨fun h => ⟨by omega,by omega,h⟩,fun h => h.2.2⟩

/-- **A section of the same size** gets the operation that copies its new bytes around its windows. The check accepts it if the
input has the bytes and the windows are in order, apart and inside of the section. -/
theorem window_exact (data : Slice Std.U8) (source : Std.Usize) (o slot : ValidatedRange) (v : View) {l : Windows} (shows : Shows v l)
    (le : o.start.val ≤ o.end.val) :
    Checks (window_patch data source o slot v)
      (source.val + (o.end.val - o.start.val) ≤ data.val.length ∧ Ordered (o.end.val - o.start.val) 0 l)
      fun p => p.output = o ∧ p.slot = slot ∧ p.windows = v ∧
        p.input.val = (data.val.drop source.val).take (o.end.val - o.start.val) := by
  obtain ⟨n,rn,en⟩ := len_exact o le
  obtain ⟨it,ws,ri,run,rfl⟩ := walk shows
  obtain ⟨b,rb,is⟩ := windows_exact o le run 0#usize (by simp)
  unfold window_patch
  rcases input_exact data source n (toStr "patch input range") with ⟨le',x,rx,ex⟩ | ⟨no,x,rx⟩
  · cases b with
    | true => exact .inl ⟨⟨by omega,by simpa using is⟩,⟨o,x,v,slot⟩,by reads [rn,rx,ri,rb],rfl,rfl,rfl,by simp only; rw [ex,en]⟩
    | false => exact .inr ⟨fun h => by simpa using is.mpr (by simpa using h.2),(),by
        reads [rn,rx,ri,rb,core.fmt.Arguments.from_str,anyhow.__private.format_err]⟩
  · exact .inr ⟨fun h => no (by omega),(),by reads [rn,rx]⟩

/-! ### A section of another size -/

/-- The new place of a section that changes its size, and its slot. Both sizes must fit in the slot, and the slot in the file. -/
theorem resized_exact (offset old new slot : Std.U64) (limit : Std.Usize) :
    Checks (resized offset old new slot limit) (old.val ≤ slot.val ∧ new.val ≤ slot.val ∧ offset.val + slot.val ≤ limit.val)
      fun r => r.1.start.val = offset.val ∧ r.1.end.val = offset.val + new.val ∧ r.2.start.val = offset.val ∧ r.2.end.val = offset.val + slot.val := by
  have top : limit.val ≤ Std.Usize.max := by scalar_tac
  unfold resized
  rcases host offset with ⟨a,ra,ea⟩ | ⟨big,e,ra⟩
  · rcases host old with ⟨b,rb,eb⟩ | ⟨big,e,rb⟩
    · rcases host new with ⟨c,rc,ec⟩ | ⟨big,e,rc⟩
      · rcases host slot with ⟨d,rd,ed⟩ | ⟨big,e,rd⟩
        · by_cases x : d.val < b.val
          · exact .inr ⟨by omega,(),by reads [ra,rb,rc,rd,x,core.fmt.Arguments.from_str,anyhow.__private.format_err]⟩
          · by_cases y : d.val < c.val
            · exact .inr ⟨by omega,(),by reads [ra,rb,rc,rd,x,y,core.fmt.Arguments.from_str,anyhow.__private.format_err]⟩
            · rcases end_exact a d limit (toStr "resized patch slot") with ⟨le,u,ru,eu⟩ | ⟨no,u,ru⟩
              · rcases end_exact a c limit (toStr "resized patch output range") with ⟨le',v,rv,ev⟩ | ⟨no,v,rv⟩
                · exact .inl ⟨by omega,(⟨a,v⟩,⟨a,u⟩),by reads [ra,rb,rc,rd,x,y,ru,rv],ea,by simp only; omega,ea,by simp only; omega⟩
                · omega
              · exact .inr ⟨by omega,(),by reads [ra,rb,rc,rd,x,y,ru]⟩
        · exact .inr ⟨by omega,(),by reads [ra,rb,rc,rd,resized.closure_3.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError.call_once]⟩
      · exact .inr ⟨by omega,(),by reads [ra,rb,rc,resized.closure_2.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError.call_once]⟩
    · exact .inr ⟨by omega,(),by reads [ra,rb,resized.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError.call_once]⟩
  · exact .inr ⟨by omega,(),by reads [ra,resized.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError.call_once]⟩

/-! ### The parts of a section that differ -/

abbrev Gap := bald_input_patch_spans.GapCopy

/-- The copies are in order in the input and in the output, and lie in both. `i` and `p` say where the ones before them end. -/
def Fit (room bytes source : Nat) : Nat → Nat → List Gap → Prop
  | _, _, [] => True
  | i, p, c :: cs => c.input_start.val ≤ c.input_end.val ∧ i ≤ c.input_start.val ∧ p ≤ c.output_start.val ∧
      c.output_start.val + (c.input_end.val - c.input_start.val) ≤ room ∧ source + c.input_end.val ≤ bytes ∧
      Fit room bytes source c.input_end.val (c.output_start.val + (c.input_end.val - c.input_start.val)) cs

/-- The checked form of a copy: a range of the file, and the input's bytes for it. -/
def Made (data : Slice Std.U8) (source : Std.Usize) (o : ValidatedRange) (c : Gap) (v : ValidatedCopy) : Prop :=
  v.output.start.val = o.start.val + c.output_start.val ∧
  v.output.end.val = o.start.val + c.output_start.val + (c.input_end.val - c.input_start.val) ∧
  v.input.val = (data.val.drop (source.val + c.input_start.val)).take (c.input_end.val - c.input_start.val)

theorem gap_one (data : Slice Std.U8) (source : Std.Usize) (o : ValidatedRange) (le : o.start.val ≤ o.end.val) (c : Gap) (i p : Std.Usize)
    (it it' : core.slice.iter.Iter Gap) (done_ : alloc.vec.Vec ValidatedCopy) (step : core.slice.iter.IteratorSliceIter.next it = ok (some c,it'))
    (room : done_.val.length < Std.Usize.max) :
    (∃ q v d, gap_patch_loop.body data source o it i p done_ = ok (cont (it',c.input_end,q,d)) ∧
        q.val = c.output_start.val + (c.input_end.val - c.input_start.val) ∧ Made data source o c v ∧ d.val = done_.val ++ [v] ∧
        c.input_start.val ≤ c.input_end.val ∧ i.val ≤ c.input_start.val ∧ p.val ≤ c.output_start.val ∧
        c.output_start.val + (c.input_end.val - c.input_start.val) ≤ o.end.val - o.start.val ∧ source.val + c.input_end.val ≤ data.val.length) ∨
    ((∃ e, gap_patch_loop.body data source o it i p done_ = ok (done (.Err e))) ∧
      ¬ (c.input_start.val ≤ c.input_end.val ∧ i.val ≤ c.input_start.val ∧ p.val ≤ c.output_start.val ∧
        c.output_start.val + (c.input_end.val - c.input_start.val) ≤ o.end.val - o.start.val ∧ source.val + c.input_end.val ≤ data.val.length)) := by
  obtain ⟨n,rn,en⟩ := len_exact o le
  have small (x y : Std.Usize) : (x < y) = (x.val < y.val) := rfl
  have fits : data.val.length ≤ Std.Usize.max := data.property
  unfold gap_patch_loop.body
  rw [show core.slice.iter.IteratorSliceIter.next it = ok (some c,it') from step]
  have sub := Usize.checked_sub_bv_spec c.input_end c.input_start
  cases h : Usize.checked_sub c.input_end c.input_start with
  | none =>
    rw [h] at sub; simp only at sub
    exact .inr ⟨⟨(),by reads [h,lift,core.option.Option.Insts.AnyhowContextTNever.context]⟩,by omega⟩
  | some m =>
    rw [h] at sub; simp only at sub
    rcases end_exact c.output_start m n (toStr "gap copy") with ⟨l,q,rq,eq_⟩ | ⟨no,q,rq⟩
    · by_cases x : c.input_start.val < i.val
      · exact .inr ⟨⟨(),by reads [h,lift,core.option.Option.Insts.AnyhowContextTNever.context,rn,rq,small,x,core.fmt.Arguments.from_str,anyhow.__private.format_err]⟩,by omega⟩
      · by_cases y : c.output_start.val < p.val
        · exact .inr ⟨⟨(),by reads [h,lift,core.option.Option.Insts.AnyhowContextTNever.context,rn,rq,small,x,y,core.fmt.Arguments.from_str,anyhow.__private.format_err]⟩,by omega⟩
        · have add := Usize.checked_add_bv_spec source c.input_start
          cases k : Usize.checked_add source c.input_start with
          | none =>
            rw [k] at add; simp only at add
            exact .inr ⟨⟨(),by reads [h,lift,core.option.Option.Insts.AnyhowContextTNever.context,rn,rq,small,x,y,k]⟩,by omega⟩
          | some s =>
            rw [k] at add; simp only at add
            have hi : o.end.val ≤ Std.Usize.max := by scalar_tac
            obtain ⟨a,ra,wa,ea⟩ := Straight.plusSize o.start c.output_start (by omega)
            obtain ⟨b,rb,wb,eb⟩ := Straight.plusSize o.start q (by omega)
            rcases input_exact data s m (toStr "gap input") with ⟨l',t,rt,et⟩ | ⟨no,t,rt⟩
            · obtain ⟨d,rd,ed⟩ := Straight.result (alloc.vec.Vec.push_spec done_ (⟨⟨a,b⟩,t⟩ : ValidatedCopy) room)
              refine .inl ⟨q,⟨⟨a,b⟩,t⟩,d,?_,by omega,⟨by simp only; omega,by simp only; omega,?_⟩,ed,by omega,by omega,by omega,by omega,by omega⟩
              · reads [h,lift,core.option.Option.Insts.AnyhowContextTNever.context,rn,rq,small,x,y,k,ra,rb,wa,wb,rt,rd]
              · simp only [et]; congr 1; · omega
                congr 1; omega
            · exact .inr ⟨⟨(),by reads [h,lift,core.option.Option.Insts.AnyhowContextTNever.context,rn,rq,small,x,y,k,ra,rb,wa,wb,rt]⟩,by omega⟩
    · exact .inr ⟨⟨(),by reads [h,lift,core.option.Option.Insts.AnyhowContextTNever.context,rn,rq]⟩,by omega⟩

theorem gaps_from (data : Slice Std.U8) (source : Std.Usize) (o : ValidatedRange) (le : o.start.val ≤ o.end.val)
    {it : core.slice.iter.Iter Gap} {cs : List Gap} (run : (IteratorSliceIter Gap).Yields it cs) (i p : Std.Usize)
    (done_ : alloc.vec.Vec ValidatedCopy) (room : done_.val.length + cs.length ≤ Std.Usize.max) :
    Checks (gap_patch_loop it data source o i p done_) (Fit (o.end.val - o.start.val) data.val.length source.val i.val p.val cs)
      fun v => ∃ new, v.val = done_.val ++ new ∧ List.Forall₂ (Made data source o) cs new := by
  unfold gap_patch_loop
  induction run generalizing i p done_ with
  | @nil s t stop =>
    refine .inl ⟨trivial,done_,?_,[],by simp,.nil⟩
    rw [loop.eq_def]
    simp only [gap_patch_loop.body]
    rw [show core.slice.iter.IteratorSliceIter.next s = ok (none,t) from stop]; simp
  | @cons s t c cs step _ ih =>
    rw [loop.eq_def]
    rcases gap_one data source o le c i p s t done_ step (by simp at room; omega) with
      ⟨q,v,d,go,eq_,made,ed,a,b,e,f,g⟩ | ⟨⟨e,go⟩,no⟩
    · simp only [go,bind_ok]
      rcases ih c.input_end q d (by rw [ed]; simp at room ⊢; omega) with ⟨fit,x,rx,new,ex,all⟩ | ⟨no,x,rx⟩
      · exact .inl ⟨⟨a,b,e,f,g,eq_ ▸ fit⟩,x,rx,v :: new,by rw [ex,ed]; simp,.cons made all⟩
      · exact .inr ⟨fun h => no (eq_ ▸ h.2.2.2.2.2),x,rx⟩
    · exact .inr ⟨fun h => no ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩,e,by simp only [go,bind_ok]⟩

/-- **A section of which only parts differ** gets one copy for each part, from the input's bytes to where the output has them. The
check accepts the parts if they are in order and lie in the input and in the section. -/
theorem gaps_exact (data : Slice Std.U8) (source : Std.Usize) (o : ValidatedRange) (cs : Slice Gap) (le : o.start.val ≤ o.end.val) :
    Checks (gap_patch data source o cs) (Fit (o.end.val - o.start.val) data.val.length source.val 0 0 cs.val)
      fun v => List.Forall₂ (Made data source o) cs.val v.val := by
  have run : (IteratorSliceIter Gap).Yields ⟨cs,0⟩ cs.val := by simpa using Iterator.Yields.ofSlice cs 0
  have := gaps_from data source o le run 0#usize 0#usize (alloc.vec.Vec.with_capacity ValidatedCopy (Slice.len cs))
    (by simp [alloc.vec.Vec.with_capacity])
  have start : gap_patch data source o cs = gap_patch_loop ⟨cs,0⟩ data source o 0#usize 0#usize
      (alloc.vec.Vec.with_capacity ValidatedCopy (Slice.len cs)) := by
    unfold gap_patch
    simp [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  rcases this with ⟨fit,x,rx,new,ex,all⟩ | ⟨no,x,rx⟩
  · exact .inl ⟨by simpa using fit,x,start.trans rx,by simp only [ex]; simpa [alloc.vec.Vec.with_capacity] using all⟩
  · exact .inr ⟨by simpa using no,x,start.trans rx⟩

/-! ### One section of a patch

What `slotted_ranges` reads from the output's headers stays arbitrary here. -/
section
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Op := ValidatedPatchOperation
abbrev Section := bald_input_cache_patch.OutputPatch
abbrev Place := core.ops.range.Range Std.Usize
abbrev Slots := Option (alloc.vec.Vec Place)

theorem Checks.ok {α ε : Type} {run : Result (core.result.Result α ε)} {accepts : Prop} {is : α → Prop} (h : Checks run accepts is)
    {x : α} (e : run = .ok (.Ok x)) : accepts ∧ is x := by
  rcases h with ⟨a,y,r,i⟩ | ⟨_,y,r⟩
  · obtain rfl : y = x := by simpa [r] using e
    exact ⟨a,i⟩
  · simp [r] at e

/-- The slot lies in one of the code sections that give their sections room. -/
def Roomy (map : Slice Std.U8) (slot : ValidatedRange) : Prop :=
  ∃ ranges : alloc.vec.Vec Place, slotted_ranges map = ok (.Ok ranges) ∧ ∃ r ∈ ranges.val, r.start.val ≤ slot.start.val ∧ slot.end.val ≤ r.end.val

/-- The remembered ranges are those of this file. -/
def Read (map : Slice Std.U8) (known : Slots) : Prop := ∀ ranges, known = some ranges → slotted_ranges map = ok (.Ok ranges)

private theorem holds_slot (ranges : Slice Place) (a b : Std.Usize) :
    ∃ rest, core.slice.iter.IteratorSliceIter.any check_slot.closure.Insts.CoreOpsFunctionFnMutTupleShared2RangeUsizeBool ⟨ranges,0⟩ (a,b) =
      ok (ranges.val.any fun r => decide (r.start.val ≤ a.val ∧ b.val ≤ r.end.val),rest) := by
  have rows := Iterator.Yields.ofSlice ranges 0
  rw [List.drop_zero] at rows
  obtain ⟨rest,run,_⟩ := rows.any check_slot.closure.Insts.CoreOpsFunctionFnMutTupleShared2RangeUsizeBool (a,b)
    (fun r => decide (r.start.val ≤ a.val ∧ b.val ≤ r.end.val)) fun r _ => by
      by_cases h : r.start.val ≤ a.val
      · have h' : r.start <= a := h
        simp only [check_slot.closure.Insts.CoreOpsFunctionFnMutTupleShared2RangeUsizeBool.call_mut,uncurry,h',h,ite_true,true_and]; rfl
      · have h' : ¬ r.start <= a := h
        simp only [check_slot.closure.Insts.CoreOpsFunctionFnMutTupleShared2RangeUsizeBool.call_mut,uncurry,h',h,ite_false,false_and,decide_false]
  exact ⟨rest,run⟩

theorem got {α β : Type} {m : Result α} {f : α → Result β} {y : β} (h : (do let x ← m; f x) = ok y) :
    ∃ x, m = ok x ∧ f x = ok y := by
  cases m with
  | ret x => exact ⟨x,rfl,by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

/-- The check of a slot, which remembers the ranges that it reads. -/
theorem slot_check {map : Slice Std.U8} {known known' : Slots} {slot : ValidatedRange}
    (old : Read map known) (run : check_slot map known slot = ok (.Ok (),known')) : Roomy map slot ∧ Read map known' := by
  have found (ranges : alloc.vec.Vec Place) {b : Bool} {rest}
      (e : core.slice.iter.IteratorSliceIter.any check_slot.closure.Insts.CoreOpsFunctionFnMutTupleShared2RangeUsizeBool
        ⟨alloc.vec.Vec.deref ranges,0⟩ (slot.start,slot.end) = ok (b,rest)) (yes : b = true) :
      ∃ r ∈ ranges.val, r.start.val ≤ slot.start.val ∧ slot.end.val ≤ r.end.val := by
    obtain ⟨_,go⟩ := holds_slot (alloc.vec.Vec.deref ranges) slot.start slot.end
    have same := congrArg Prod.fst (ok_injective (go.symm.trans e))
    obtain ⟨r,m,c⟩ := List.any_eq_true.mp (same.trans yes)
    exact ⟨r,by simpa [alloc.vec.Vec.deref] using m,of_decide_eq_true c⟩
  unfold check_slot at run
  cases known with
  | some ranges =>
    dsimp only at run
    obtain ⟨i,ei,run⟩ := got run
    obtain rfl := ok_injective ei
    obtain ⟨⟨b,rest⟩,eb,run⟩ := got run
    cases b with
    | true =>
      obtain ⟨_,rfl⟩ := Prod.mk.inj (ok_injective run)
      exact ⟨⟨ranges,old ranges rfl,found ranges eb rfl⟩,old⟩
    | false =>
      obtain ⟨_,_,run⟩ := got run
      obtain ⟨_,_,run⟩ := got run
      simp at run
  | none =>
    dsimp only at run
    obtain ⟨r,e,run⟩ := got run
    obtain ⟨c,ec,run⟩ := got run
    cases r with
    | Err _ =>
      obtain rfl := ok_injective ec
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok ranges =>
      obtain rfl := ok_injective ec
      dsimp only at run
      obtain ⟨⟨ranges',back⟩,ei,run⟩ := got run
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_injective ei)
      obtain ⟨i,ei,run⟩ := got run
      obtain rfl := ok_injective ei
      obtain ⟨⟨b,rest⟩,eb,run⟩ := got run
      cases b with
      | true =>
        obtain ⟨_,rfl⟩ := Prod.mk.inj (ok_injective run)
        exact ⟨⟨ranges,e,found ranges eb rfl⟩,fun _ h => by obtain rfl := Option.some.inj h; exact e⟩
      | false =>
        obtain ⟨_,_,run⟩ := got run
        obtain ⟨_,_,run⟩ := got run
        simp at run

/-- The ranges of the file that a section claims for itself: its slot, unless that is empty. -/
def claims (slot : ValidatedRange) : List Place := if slot.start = slot.end then [] else [⟨slot.start,slot.end⟩]

/-- The bytes of the input from `start`, `len` of them. -/
def Bytes (data : Slice Std.U8) (start : Std.Usize) (len : Nat) (s : Slice Std.U8) : Prop :=
  start.val + len ≤ data.val.length ∧ s.val = (data.val.drop start.val).take len

/-- The place of a section of the same size, and its slot, which is larger only in a code section that gives room. -/
structure Same (map : Slice Std.U8) (off size zero_to : Std.U64) (o slot : ValidatedRange) : Prop where
  start : o.start.val = off.val
  stop : o.end.val = off.val + size.val
  inside : o.end.val ≤ map.val.length
  from_ : slot.start = o.start
  upto : slot.end.val = max o.end.val (off.val + zero_to.val)
  room : slot.end.val ≤ map.val.length
  allowed : o.end.val < slot.end.val → Roomy map slot

/-- **What the check makes of one section**: its operations, and the ranges that they claim. -/
inductive Planned (map : Slice Std.U8) (first : Originals) (data : Slice Std.U8) (s : Section) : List Op → List Place → Prop
  /-- The section is not in the output. -/
  | absent (none_ : s.out_off = none) (sized : ∀ w, s.mode ≠ .FieldWrites w) : Planned map first data s [] []
  /-- All of its new bytes, around the windows. -/
  | window {windows zero_to off} (p : ValidatedWindowPatch) (mode : s.mode = .Window windows zero_to) (at_ : s.out_off = some off)
      (place : Same map off s.size zero_to p.output p.slot) (bytes : Bytes data s.src_off s.size.val p.input)
      (view : bald_input_patch_spans.union.WindowUnion.view windows = ok p.windows)
      (ordered : ∀ l, Shows p.windows l → Ordered s.size.val 0 l) : Planned map first data s [.Window p] (claims p.slot)
  /-- The parts of its new bytes that differ. -/
  | gaps {copies zero_to off} (g : ValidatedGapsPatch) (mode : s.mode = .Gaps copies zero_to) (at_ : s.out_off = some off)
      (place : Same map off s.size zero_to g.output g.slot) (fit : Fit s.size.val data.val.length s.src_off.val 0 0 copies.val)
      (made : List.Forall₂ (Made data s.src_off g.output) copies.val g.copies.val) : Planned map first data s [.Gaps g] (claims g.slot)
  /-- Its new bytes at another size in the same slot, and its relocated fields. -/
  | resize {new slot moves align skip off} (r : ValidatedResizePatch) (mode : s.mode = .Resize new slot moves align skip) (at_ : s.out_off = some off)
      (small : s.size.val ≤ slot.val ∧ new.val ≤ slot.val) (inside : off.val + slot.val ≤ map.val.length)
      (place : r.output.start.val = off.val ∧ r.output.end.val = off.val + new.val ∧ r.slot.start.val = off.val ∧ r.slot.end.val = off.val + slot.val)
      (room : Roomy map r.slot) (bytes : Bytes data s.src_off new.val r.input)
      (fields : moved_fields map first r.output r.slot r.input (alloc.vec.Vec.deref moves) = ok (.Ok r.writes)) :
      Planned map first data s [.Resize r] (claims r.slot)
  /-- Single fields, each as a whole. -/
  | fields {writes} (ws : List ValidatedWrite) (mode : s.mode = .FieldWrites writes)
      (made : List.Forall₂ (fun w f => (1 ≤ w.width.val ∧ w.width.val ≤ 8 ∧ w.output_offset.val + w.width.val ≤ map.val.length) ∧
        f.output.start.val = w.output_offset.val ∧ f.output.end.val = w.output_offset.val + w.width.val ∧
        f.bytes = core.num.U64.to_le_bytes w.value) writes.val ws) :
      Planned map first data s (ws.map .FieldWrite) (ws.map fun f => ⟨f.output.start,f.output.end⟩)

/-- Go on behind one step, which returned. -/
macro "one_step" run:ident "as" x:rintroPat e:ident : tactic => `(tactic| (
  obtain ⟨y,ey,next⟩ := got $run
  clear $run
  have $run := next
  clear next
  revert $run ey
  revert y
  rintro $x $e:ident $run:ident))

/-- Go on behind a `?`: the value was not an error. -/
macro "past" run:ident "as" r:ident e:ident : tactic => `(tactic| (
  one_step $run as $r:ident $e
  rcases $r:ident with $r | $r <;> (one_step $run as c ec; have ec := ok_injective ec; subst ec)
  on_goal 2 => (exfalso; simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at $run:ident)
  try dsimp only at $run:ident))

theorem pushed {T : Type} {v w : alloc.vec.Vec T} {x : T} (run : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  by_cases room : v.val.length < Std.Usize.max
  · obtain ⟨w',go,is⟩ := Straight.result (alloc.vec.Vec.push_spec v x room)
    obtain rfl := ok_injective (go.symm.trans run); exact is
  · exfalso
    unfold alloc.vec.Vec.push at run
    dsimp only at run
    split at run
    · rename_i h; simp at h; scalar_tac
    · simp at run

private theorem claimed {ds : alloc.vec.Vec Place} {slot : ValidatedRange} {β : Type} {f : alloc.vec.Vec Place → Result β} {y : β}
    (run : (do
      let b ← ValidatedRange.is_empty slot
      let ds' ← if b then ok ds else do
        let r ← ValidatedRange.as_range slot
        alloc.vec.Vec.push ds r
      f ds') = ok y) : ∃ ds', ds'.val = ds.val ++ claims slot ∧ f ds' = ok y := by
  obtain ⟨b,eb,run⟩ := got run
  obtain ⟨ds',ed,run⟩ := got run
  refine ⟨ds',?_,run⟩
  have eb : decide (slot.start = slot.end) = b := by simpa [ValidatedRange.is_empty] using eb
  unfold claims
  by_cases h : slot.start = slot.end
  · obtain rfl : b = true := by rw [← eb]; simp [h]
    obtain rfl := ok_injective ed
    simp [h]
  · obtain rfl : b = false := by rw [← eb]; simp [h]
    obtain ⟨r,er,ed⟩ := got ed
    obtain rfl := ok_injective er
    rw [pushed ed]; simp [h]

/-- What an accepted window patch holds, whatever its windows are. -/
private theorem window_fields {data : Slice Std.U8} {source : Std.Usize} {o slot : ValidatedRange} {v : View} {p : ValidatedWindowPatch}
    (run : window_patch data source o slot v = ok (.Ok p)) (le : o.start.val ≤ o.end.val) :
    p.output = o ∧ p.slot = slot ∧ p.windows = v ∧ Bytes data source (o.end.val - o.start.val) p.input := by
  unfold window_patch at run
  one_step run as n en
  obtain ⟨m,em,is⟩ := len_exact o le
  obtain rfl := ok_injective (em.symm.trans en)
  past run as x ex
  obtain ⟨a,b⟩ := (input_exact data source m _).ok ex
  one_step run as it ei
  one_step run as b' eb
  rw [is] at a b
  cases b' with
  | true => obtain rfl : _ = p := by simpa using run
            exact ⟨rfl,rfl,rfl,a,b⟩
  | false =>
    one_step run as _ _u
    one_step run as _ _u
    simp at run

/-- The common start of a section of the same size, up to its slot. -/
private theorem same_place {map : Slice Std.U8} {off size zero_to : Std.U64} {out slot}
    (eo : section_output (some off) size (Slice.len map) = ok (.Ok (some out))) (es : section_slot out zero_to (Slice.len map) = ok (.Ok slot))
    (room : slot.end > out.end → Roomy map slot) : Same map off size zero_to out slot ∧ out.start.val ≤ out.end.val := by
  obtain ⟨le,o,e,a,b⟩ := (output_exact off size (Slice.len map)).ok eo
  obtain rfl : out = o := by simpa using e
  simp only [Slice.len_val] at le
  have up : out.start.val ≤ out.end.val := by omega
  have len : out.end.val ≤ (Slice.len map).val := by simp only [Slice.len_val]; omega
  obtain ⟨le',c,d⟩ := (slot_exact out zero_to (Slice.len map) up len).ok es
  simp only [Slice.len_val] at le' len
  exact ⟨⟨a,b,by simpa using len,c,by omega,by simp [Slice.length] at *; omega,room⟩,up⟩

omit [Calls σ] in
private theorem fields_from (map : Slice Std.U8) {it : core.slice.iter.Iter bald_input_cache_patch.FieldWrite} {ws}
    (all : (IteratorSliceIter bald_input_cache_patch.FieldWrite).Yields it ws) {ds ds' : alloc.vec.Vec Place} {ops ops' : alloc.vec.Vec Op}
    (run : section_operations_loop it ds ops map = ok (.Ok (),ds',ops')) :
    ∃ fs : List ValidatedWrite, ops'.val = ops.val ++ fs.map .FieldWrite ∧ ds'.val = ds.val ++ (fs.map fun f => ⟨f.output.start,f.output.end⟩) ∧
      List.Forall₂ (fun w f => (1 ≤ w.width.val ∧ w.width.val ≤ 8 ∧ w.output_offset.val + w.width.val ≤ map.val.length) ∧
        f.output.start.val = w.output_offset.val ∧ f.output.end.val = w.output_offset.val + w.width.val ∧
        f.bytes = core.num.U64.to_le_bytes w.value) ws fs := by
  unfold section_operations_loop at run
  induction all generalizing ds ops with
  | @nil s t stop =>
    rw [loop.eq_def] at run
    simp only [section_operations_loop.body] at run
    rw [show core.slice.iter.IteratorSliceIter.next s = ok (none,t) from stop] at run
    simp at run
    obtain ⟨rfl,rfl⟩ := run
    exact ⟨[],by simp,by simp,.nil⟩
  | @cons s t w ws step _ ih =>
    rw [loop.eq_def] at run
    one_step run as c ec
    dsimp only [section_operations_loop.body] at ec
    rw [show core.slice.iter.IteratorSliceIter.next s = ok (some w,t) from step] at ec
    obtain ⟨p,ep,ec⟩ := got ec
    obtain rfl := ok_injective ep
    obtain ⟨r,er,ec⟩ := got ec
    obtain ⟨q,eq_,ec⟩ := got ec
    rcases r with f | e
    · obtain rfl := ok_injective eq_
      dsimp only at ec
      obtain ⟨o,eo,ec⟩ := got ec
      obtain rfl := ok_injective eo
      obtain ⟨o,eo,ec⟩ := got ec
      obtain rfl := ok_injective eo
      obtain ⟨d,ed,ec⟩ := got ec
      obtain ⟨p,ep,ec⟩ := got ec
      obtain rfl := ok_injective ec
      obtain ⟨fs,a,b,all⟩ := ih run
      have := (repair_exact w (Slice.len map)).ok er
      refine ⟨f :: fs,by rw [a,pushed ep]; simp,by rw [b,pushed ed]; simp,.cons (by simpa using this) all⟩
    · obtain rfl := ok_injective eq_
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at ec
      subst ec
      simp at run

/-- **One section of a patch.** If the check accepts a section, it adds exactly the operation and the claimed range that
`Planned` describes, behind those of the sections before it. -/
theorem section_sound {map data : Slice Std.U8} {first : Originals} {known known' : Slots} {s : Section} {ds ds' : alloc.vec.Vec Place}
    {ops ops' : alloc.vec.Vec Op} (old : Read map known) (run : section_operations (map,first,known) (data,s) ds ops = ok (.Ok (),ops',known',ds')) :
    Read map known' ∧ ∃ new places, ops'.val = ops.val ++ new ∧ ds'.val = ds.val ++ places ∧ Planned map first data s new places := by
  obtain ⟨out_off,size,src_off,mode⟩ := s
  unfold section_operations at run
  cases mode with
  | FieldWrites writes =>
    dsimp only at run
    one_step run as it ei
    obtain rfl := ok_injective ei
    one_step run as ⟨r,d,o⟩ el
    simp at run
    obtain ⟨rfl,rfl,rfl,rfl⟩ := run
    have all : (IteratorSliceIter bald_input_cache_patch.FieldWrite).Yields ⟨alloc.vec.Vec.deref writes,0⟩ writes.val := by
      simpa [alloc.vec.Vec.deref] using Iterator.Yields.ofSlice (alloc.vec.Vec.deref writes) 0
    obtain ⟨fs,a,b,made⟩ := fields_from map all el
    exact ⟨old,_,_,a,b,.fields fs rfl made⟩
  | Resize new slot moves align skip =>
    dsimp only at run
    rcases out_off with _ | off
    · simp at run
      obtain ⟨rfl,rfl,rfl⟩ := run
      exact ⟨old,[],[],by simp,by simp,.absent rfl (by simp)⟩
    past run as q eq_
    obtain ⟨out,room⟩ := q
    obtain ⟨⟨a,b,c⟩,d1,d2,d3,d4⟩ := (resized_exact off size new slot (Slice.len map)).ok eq_
    dsimp only at d1 d2 d3 d4
    one_step run as ⟨u,k⟩ ek
    rcases u with u | u <;> (one_step run as c' ec; obtain rfl := ok_injective ec)
    on_goal 2 => (exfalso; simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run)
    obtain ⟨d,ed,run⟩ := claimed run
    one_step run as n en
    past run as bytes eb
    past run as ws ew
    one_step run as o eo
    simp at run
    obtain ⟨rfl,rfl,rfl⟩ := run
    obtain ⟨m,em,is⟩ := len_exact out (by omega)
    obtain rfl := ok_injective (em.symm.trans en)
    obtain ⟨le,all⟩ := (input_exact data src_off m _).ok eb
    have wide : m.val = new.val := by omega
    rw [wide] at le all
    exact ⟨(slot_check old ek).2,_,_,pushed eo,ed,.resize ⟨out,bytes,room,ws⟩ rfl rfl ⟨a,b⟩ (by simpa using c) ⟨d1,d2,d3,d4⟩ (slot_check old ek).1 ⟨le,all⟩ ew⟩
  | Window windows zero_to =>
    dsimp only at run
    past run as r er
    rcases out_off with _ | off
    · obtain rfl : r = none := by simpa [section_output] using er.symm
      simp at run
      obtain ⟨rfl,rfl,rfl⟩ := run
      exact ⟨old,[],[],by simp,by simp,.absent rfl (by simp)⟩
    rcases r with _ | out
    · obtain ⟨_,o,e,_⟩ := (output_exact off size (Slice.len map)).ok er
      cases e
    dsimp only at run
    past run as slot es
    split at run
    · one_step run as ⟨u,k⟩ ek
      rcases u with u | u <;> (one_step run as c ec; obtain rfl := ok_injective ec)
      on_goal 2 => (exfalso; simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run)
      obtain ⟨place,up⟩ := same_place er es fun _ => (slot_check old ek).1
      obtain ⟨d,ed,run⟩ := claimed run
      one_step run as v ev
      past run as p ep
      one_step run as o eo
      simp at run
      obtain ⟨rfl,rfl,rfl⟩ := run
      obtain ⟨rfl,rfl,rfl,bytes⟩ := window_fields ep up
      have wide : p.output.end.val - p.output.start.val = size.val := by rw [place.stop,place.start]; exact Nat.add_sub_cancel_left ..
      rw [wide] at bytes
      exact ⟨(slot_check old ek).2,_,_,pushed eo,ed,.window p rfl rfl place bytes ev fun l shows => by
        rw [← wide]; exact ((window_exact data src_off p.output p.slot p.windows shows up).ok ep).1.2⟩
    · obtain ⟨place,up⟩ := same_place er es fun h => absurd h (by assumption)
      obtain ⟨d,ed,run⟩ := claimed run
      one_step run as v ev
      past run as p ep
      one_step run as o eo
      simp at run
      obtain ⟨rfl,rfl,rfl⟩ := run
      obtain ⟨rfl,rfl,rfl,bytes⟩ := window_fields ep up
      have wide : p.output.end.val - p.output.start.val = size.val := by rw [place.stop,place.start]; exact Nat.add_sub_cancel_left ..
      rw [wide] at bytes
      exact ⟨old,_,_,pushed eo,ed,.window p rfl rfl place bytes ev fun l shows => by
        rw [← wide]; exact ((window_exact data src_off p.output p.slot p.windows shows up).ok ep).1.2⟩
  | Gaps copies zero_to =>
    dsimp only at run
    past run as r er
    rcases out_off with _ | off
    · obtain rfl : r = none := by simpa [section_output] using er.symm
      simp at run
      obtain ⟨rfl,rfl,rfl⟩ := run
      exact ⟨old,[],[],by simp,by simp,.absent rfl (by simp)⟩
    rcases r with _ | out
    · obtain ⟨_,o,e,_⟩ := (output_exact off size (Slice.len map)).ok er
      cases e
    dsimp only at run
    past run as slot es
    split at run
    · one_step run as ⟨u,k⟩ ek
      rcases u with u | u <;> (one_step run as c ec; obtain rfl := ok_injective ec)
      on_goal 2 => (exfalso; simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run)
      obtain ⟨place,up⟩ := same_place er es fun _ => (slot_check old ek).1
      obtain ⟨d,ed,run⟩ := claimed run
      past run as v ev
      one_step run as o eo
      simp at run
      obtain ⟨rfl,rfl,rfl⟩ := run
      obtain ⟨fit,made⟩ := (gaps_exact data src_off out (alloc.vec.Vec.deref copies) up).ok ev
      have wide : out.end.val - out.start.val = size.val := by rw [place.stop,place.start]; exact Nat.add_sub_cancel_left ..
      rw [wide] at fit
      exact ⟨(slot_check old ek).2,_,_,pushed eo,ed,.gaps ⟨out,v,slot⟩ rfl rfl place (by simpa [alloc.vec.Vec.deref] using fit) (by simpa [alloc.vec.Vec.deref] using made)⟩
    · obtain ⟨place,up⟩ := same_place er es fun h => absurd h (by assumption)
      obtain ⟨d,ed,run⟩ := claimed run
      past run as v ev
      one_step run as o eo
      simp at run
      obtain ⟨rfl,rfl,rfl⟩ := run
      obtain ⟨fit,made⟩ := (gaps_exact data src_off out (alloc.vec.Vec.deref copies) up).ok ev
      have wide : out.end.val - out.start.val = size.val := by rw [place.stop,place.start]; exact Nat.add_sub_cancel_left ..
      rw [wide] at fit
      exact ⟨old,_,_,pushed eo,ed,.gaps ⟨out,v,slot⟩ rfl rfl place (by simpa [alloc.vec.Vec.deref] using fit) (by simpa [alloc.vec.Vec.deref] using made)⟩

/-! ### The relocated fields of a resized section -/

abbrev Move := bald_input_patch_relocs.RelocTransplant

theorem host32 {x : Std.U32} {y : Std.Usize} (run : core.convert.num.ptr_try_from_impls.TryFromUsizeU32.try_from x = ok (.Ok y)) :
    y.val = x.val := by
  obtain ⟨r,go,z,e,is⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU32.try_from.step_spec x)
  obtain rfl := ok_injective (go.symm.trans run)
  obtain rfl : y = z := by simpa using e
  exact is

/-- One relocated field: it lay in the slot, it lies in the new bytes, and `compile_transplant` makes its new value. -/
structure Moved (map : Slice Std.U8) (first : Originals) (o slot : ValidatedRange) (input : Slice Std.U8) (t : Move) (w : ValidatedWrite) : Prop where
  made : ∃ (n : Std.U8) (bytes : Slice Std.U8), bald_input_patch_relocs.PatchReloc.width t.reloc = ok n ∧
    t.old_offset.val + n.val ≤ slot.end.val - slot.start.val ∧ t.new_offset.val + n.val ≤ o.end.val - o.start.val ∧
    bytes.val = (input.val.drop t.new_offset.val).take n.val ∧ compile_transplant map first o.start t bytes = ok (.Ok w)

private theorem context_ok {T C : Type} {i : core.fmt.Display C} {x : Option T} {c : C} {y : T}
    (run : core.option.Option.Insts.AnyhowContextTNever.context i x c = ok (.Ok y)) : x = some y := by
  cases x with
  | none => simp [core.option.Option.Insts.AnyhowContextTNever.context] at run
  | some z => simpa [core.option.Option.Insts.AnyhowContextTNever.context] using run

theorem mapped_ok {T E F G : Type} {i : core.ops.function.FnOnce F E G} {r : core.result.Result T E} {f : F} {y : T}
    (run : core.result.Result.map_err i r f = ok (.Ok y)) : r = .Ok y := by
  cases r with
  | Ok z => simpa [core.result.Result.map_err] using run
  | Err e =>
    exfalso
    simp only [core.result.Result.map_err] at run
    obtain ⟨_,_,run⟩ := got run
    simp at run

/-- Go on behind a `?` in a loop, whose error would have been the result. -/
local macro "past_in_loop" at_:ident "of" run:ident "as" r:ident e:ident : tactic => `(tactic| (
  one_step $at_ as $r:ident $e
  rcases $r:ident with $r | $r <;> (one_step $at_ as c ec; have ec := ok_injective ec; subst ec)
  on_goal 2 => (exfalso; simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at $at_:ident; subst $at_:ident; simp at $run:ident)
  try dsimp only at $at_:ident))

private theorem moves_from {map input : Slice Std.U8} {first : Originals} {o slot : ValidatedRange} (up : o.start.val ≤ o.end.val)
    (up' : slot.start.val ≤ slot.end.val) (len : input.val.length = o.end.val - o.start.val) {it : core.slice.iter.Iter Move} {ts}
    (all : (IteratorSliceIter Move).Yields it ts) {done_ v : alloc.vec.Vec ValidatedWrite}
    (run : moved_fields_loop it map first o slot input done_ = ok (.Ok v)) :
    ∃ new, v.val = done_.val ++ new ∧ List.Forall₂ (Moved map first o slot input) ts new := by
  unfold moved_fields_loop at run
  induction all generalizing done_ with
  | @nil s t stop =>
    rw [loop.eq_def] at run
    simp only [moved_fields_loop.body] at run
    rw [show core.slice.iter.IteratorSliceIter.next s = ok (none,t) from stop] at run
    simp at run
    exact ⟨[],by simp [run],.nil⟩
  | @cons s t x ts step _ ih =>
    rw [loop.eq_def] at run
    obtain ⟨c,ec,run⟩ := got run
    dsimp only [moved_fields_loop.body] at ec
    rw [show core.slice.iter.IteratorSliceIter.next s = ok (some x,t) from step] at ec
    one_step ec as p ep
    obtain rfl := ok_injective ep
    one_step ec as n en
    one_step ec as width ew
    obtain rfl := ok_injective ew
    have wide : (core.convert.num.FromUsizeU8.from n).val = n.val := by simp
    generalize core.convert.num.FromUsizeU8.from n = width at ec wide
    one_step ec as q eq_
    one_step ec as r er
    rcases r with a | a <;> (one_step ec as c ec'; have ec' := ok_injective ec'; subst ec')
    on_goal 2 => (exfalso; simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at ec; subst ec; simp at run)
    dsimp only at ec
    have ea := host32 ((mapped_ok er) ▸ eq_)
    clear er eq_
    one_step ec as q eq_
    one_step ec as r er
    rcases r with b | b <;> (one_step ec as c ec'; have ec' := ok_injective ec'; subst ec')
    on_goal 2 => (exfalso; simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at ec; subst ec; simp at run)
    dsimp only at ec
    have eb := host32 ((mapped_ok er) ▸ eq_)
    clear er eq_
    one_step ec as u eu
    obtain rfl := ok_injective eu
    past_in_loop ec of run as olds eo
    one_step ec as u eu
    obtain rfl := ok_injective eu
    past_in_loop ec of run as news ew'
    have so := Usize.checked_add_bv_spec a width
    have sn := Usize.checked_add_bv_spec b width
    rw [context_ok eo] at so; rw [context_ok ew'] at sn
    dsimp only at so sn
    one_step ec as m em
    obtain ⟨m',em',is⟩ := len_exact slot up'
    obtain rfl := ok_injective (em'.symm.trans em)
    have small (x y : Std.Usize) : (x > y) = (y.val < x.val) := rfl
    by_cases h : m'.val < olds.val
    · exfalso
      simp only [small,h,ite_true] at ec
      one_step ec as _ _u; one_step ec as _ _u
      obtain rfl := ok_injective ec
      simp at run
    simp only [small,h,ite_false] at ec
    one_step ec as k ek
    obtain ⟨k',ek',is'⟩ := len_exact o up
    obtain rfl := ok_injective (ek'.symm.trans ek)
    by_cases h' : k'.val < news.val
    · exfalso
      simp only [h',ite_true] at ec
      one_step ec as _ _u; one_step ec as _ _u
      obtain rfl := ok_injective ec
      simp at run
    simp only [h',ite_false] at ec
    one_step ec as bytes ey
    obtain ⟨bytes',cut,sv,_⟩ := Straight.result (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨b,news⟩ input
      (by change b.val ≤ news.val; omega) (by change news.val ≤ input.val.length; omega))
    obtain rfl := ok_injective (cut.symm.trans ey)
    past_in_loop ec of run as w ew''
    one_step ec as d ed
    obtain rfl := ok_injective ec
    obtain ⟨new,ev,made⟩ := ih run
    refine ⟨w :: new,by rw [ev,pushed ed]; simp,.cons ⟨n,bytes',en,by omega,by omega,?_,ew''⟩ made⟩
    simp only [sv,List.slice]
    rw [eb]; congr 1; omega

/-- **The relocated fields of a resized section**: one for each relocation of the plan, in order. -/
theorem moved_sound {map first input} {o slot : ValidatedRange} {ts : Slice Move} {v : alloc.vec.Vec ValidatedWrite} (up : o.start.val ≤ o.end.val)
    (up' : slot.start.val ≤ slot.end.val) (len : input.val.length = o.end.val - o.start.val)
    (run : moved_fields map first o slot input ts = ok (.Ok v)) : List.Forall₂ (Moved map first o slot input) ts.val v.val := by
  have all : (IteratorSliceIter Move).Yields ⟨ts,0⟩ ts.val := by simpa using Iterator.Yields.ofSlice ts 0
  unfold moved_fields at run
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok] at run
  obtain ⟨new,e,made⟩ := moves_from up up' len all run
  rw [e]; simpa [alloc.vec.Vec.with_capacity] using made

/-- Each field of a resized section that the check accepts comes from its relocation. -/
theorem resized_fields {map data : Slice Std.U8} {first s ps} {r : ValidatedResizePatch}
    (plan : Planned map first data s [.Resize r] ps) :
    ∃ new slot moves align skip, s.mode = .Resize new slot moves align skip ∧
      List.Forall₂ (Moved map first r.output r.slot r.input) moves.val r.writes.val := by
  generalize e : [ValidatedPatchOperation.Resize r] = ops at plan
  cases plan with
  | absent => simp at e
  | window => simp at e
  | gaps => simp at e
  | fields ws => cases ws <;> simp at e
  | resize r' mode at_ small inside place room bytes fields =>
    obtain rfl : r = r' := by simpa using e
    refine ⟨_,_,_,_,_,mode,?_⟩
    have := moved_sound (by omega) (by omega) (by rw [bytes.2,List.length_take,List.length_drop]; have := bytes.1; omega) fields
    simpa [alloc.vec.Vec.deref] using this

abbrev Reloc := bald_input_patch_relocs.PatchReloc

/-- What a moved field holds, from the old one `old`: the same bytes for an absolute address and for a field that did not move.
A distance from the field is corrected by how far the field moved, which `project_pc` does. -/
def Holds (t : Move) (big : Bool) (old : List Std.U8) (w : ValidatedWrite) : Prop :=
  match t.reloc with
  | .Abs _ => w.bytes.val.take old.length = old
  | .Fixed _ => t.old_offset.val = t.new_offset.val ∧ w.bytes.val.take old.length = old
  | .Pc _ => ∃ s : Slice Std.U8, s.val = old ∧ bald_input_patch_relocs.width.RelocTransplant.project_pc t s big = ok (some w.bytes)
  | .Branch26 _ => t.old_offset.val = t.new_offset.val ∧ w.bytes.val.take old.length = old

private theorem tail_sound {off new width : Std.Usize} {bytes : Array Std.U8 8#usize} {w : ValidatedWrite}
    (run : (do
      let o4 ← lift (Usize.checked_add off new)
      let r3 ← core.option.Option.Insts.AnyhowContextTNever.context (core.fmt.DisplayShared Str.Insts.CoreFmtDisplay) o4
        (toStr "new transplant output offset overflows")
      let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf3 with
      | core.ops.control_flow.ControlFlow.Continue val3 =>
        let o5 ← lift (Usize.checked_add val3 width)
        let r4 ← core.option.Option.Insts.AnyhowContextTNever.context (core.fmt.DisplayShared Str.Insts.CoreFmtDisplay) o5
          (toStr "new transplant output range overflows")
        let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
        match cf4 with
        | core.ops.control_flow.ControlFlow.Continue val4 => ok (core.result.Result.Ok ({ output := { start := val3, «end» := val4 }, bytes } : ValidatedWrite))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual ValidatedWrite (core.convert.FromSame anyhow.Error) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual ValidatedWrite (core.convert.FromSame anyhow.Error) residual) = ok (.Ok w)) :
    w.output.start.val = off.val + new.val ∧ w.output.end.val = off.val + new.val + width.val ∧ w.bytes = bytes := by
  one_step run as u eu
  obtain rfl := ok_injective eu
  past run as a ea
  one_step run as u eu
  obtain rfl := ok_injective eu
  past run as b eb
  have sa := Usize.checked_add_bv_spec off new
  have sb := Usize.checked_add_bv_spec a width
  rw [context_ok ea] at sa; rw [context_ok eb] at sb
  dsimp only at sa sb
  obtain rfl : _ = w := by simpa using run
  exact ⟨by simp only; omega,by simp only; omega,rfl⟩

private theorem copied_sound {width : Std.Usize} {old s0 s1 : Slice Std.U8} {back : Slice Std.U8 → Array Std.U8 8#usize}
    (cut : core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8))
      (Array.repeat 8#usize 0#u8) { «end» := width } = ok (s0,back)) (copy : core.slice.Slice.copy_from_slice core.marker.CopyU8 s0 old = ok s1) :
    (back s1).val.take old.val.length = old.val := by
  have eight : (Array.repeat 8#usize 0#u8).to_slice.length = 8 := by simp
  have small : width.val ≤ 8 := by
    by_contra h
    have big : ¬ width.val ≤ (Array.repeat 8#usize 0#u8).to_slice.length := by rw [eight]; exact h
    simp only [core.array.Array.index_mut,core.ops.index.IndexMutSlice,core.slice.index.Slice.index_mut,
      core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,big,↓reduceIte,↓reduceDIte] at cut
    simp at cut
  obtain ⟨⟨s,b⟩,go,_,len,put⟩ := Straight.result (Array.index_mut_SliceIndexRangeToUsizeSlice (Array.repeat 8#usize 0#u8) { «end» := width } (by scalar_tac))
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_injective (go.symm.trans cut))
  by_cases same : s.length = old.length
  · obtain ⟨c,run,rfl⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s old same)
    obtain rfl := ok_injective (run.symm.trans copy)
    rw [put]
    have few : c.val.length ≤ 8 := by simp only [Slice.length] at same len; omega
    have : (Array.repeat 8#usize 0#u8).val.length = 8 := by simp
    unfold List.setSlice!
    simp [Nat.min_eq_left few]
  · exfalso
    unfold core.slice.Slice.copy_from_slice at copy
    split at copy
    · rename_i h; exact same (by simpa using congrArg UScalar.val h)
    · simp at copy

private theorem bounded (x : List Std.U8) : Stub.unsigned x < 256 ^ x.length := by
  induction x with
  | nil => simp [Stub.unsigned]
  | cons a x ih =>
    have ha : a.val < 256 := by scalar_tac
    simp only [Stub.unsigned,List.length_cons,pow_succ]; omega

private theorem low_bytes (x l : List Std.U8) (le : x.length ≤ l.length) (h : Stub.unsigned l % 256 ^ x.length = Stub.unsigned x) : l.take x.length = x := by
  induction x generalizing l with
  | nil => rfl
  | cons a x ih =>
    cases l with
    | nil => simp at le
    | cons b l =>
      simp only [Stub.unsigned,List.length_cons,pow_succ] at h le ⊢
      have ha : a.val < 256 := by scalar_tac
      have hb : b.val < 256 := by scalar_tac
      have cut := Nat.div_add_mod (b.val + 256 * Stub.unsigned l) (256 ^ x.length * 256)
      rw [h,Nat.mul_right_comm] at cut
      generalize (b.val + 256 * Stub.unsigned l) / (256 ^ x.length * 256) = q at cut
      have same : b.val = a.val := by omega
      have rest : Stub.unsigned l = Stub.unsigned x + 256 ^ x.length * q := by omega
      rw [List.take_succ_cons,ih l (by omega) (by rw [rest,Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt (bounded x)),
        UScalar.eq_of_val_eq same]

private theorem word_kept (x : Array Std.U8 4#usize) :
    (core.num.U64.to_le_bytes (core.convert.num.FromU64U32.from (core.num.U32.from_le_bytes x))).val.take 4 = x.val := by
  have len : x.val.length = 4 := x.property
  have := low_bytes x.val (core.num.U64.to_le_bytes (core.convert.num.FromU64U32.from (core.num.U32.from_le_bytes x))).val
    (by rw [len]; simp) (by
      rw [LeFields.value64,len]
      have : (core.convert.num.FromU64U32.from (core.num.U32.from_le_bytes x)).val = Stub.unsigned x.val := by rw [← Stub.word32]; simp
      rw [this,← Stub.word32]
      exact Nat.mod_eq_of_lt (by scalar_tac))
  rwa [len] at this

private theorem word_of {old : Slice Std.U8} {x : Array Std.U8 4#usize}
    (run : core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 old = ok (.Ok x)) : x.val = old.val := by
  obtain ⟨r,go,is⟩ := Straight.result (core.array.TryFromArrayCopySlice.try_from.step 4#usize core.marker.CopyU8 old)
  obtain rfl := ok_injective (go.symm.trans run)
  exact is.1

/-- The byte order that the file's ELF header names. -/
def Order (map : Slice Std.U8) (big : Bool) : Prop := ∃ o, core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) map 5#usize = ok o ∧
  core.option.PartialEqOption.eq (core.cmp.PartialEqShared core.cmp.PartialEqU8) o (some bald_elf_types.ELFDATA2MSB) = ok big

/-- **One relocated field**: it goes to its new place with the value that `Holds` describes, read from the output before earlier repairs. -/
theorem transplant_sound {map input : Slice Std.U8} {first : Originals} {off : Std.Usize} {t : Move} {w : ValidatedWrite}
    (run : compile_transplant map first off t input = ok (.Ok w)) :
    ∃ (n : Std.U8) (a b : Std.Usize) (old : Slice Std.U8) (big : Bool) (rest : _), bald_input_patch_relocs.PatchReloc.width t.reloc = ok n ∧
      a.val = off.val + t.old_offset.val ∧ b.val = a.val + n.val ∧
      original_field map { start := a, «end» := b } first (Array.repeat 8#usize 0#u8) = ok (some old,rest) ∧
      w.output.start.val = off.val + t.new_offset.val ∧ w.output.end.val = off.val + t.new_offset.val + n.val ∧ Holds t big old.val w ∧ Order map big := by
  have big32 (x : Std.U32) : (UScalar.cast .Usize x).val = x.val := by simp
  unfold compile_transplant at run
  one_step run as n en
  one_step run as width eu
  obtain rfl := ok_injective eu
  have wide : (core.convert.num.FromUsizeU8.from n).val = n.val := by simp
  generalize core.convert.num.FromUsizeU8.from n = width at run wide
  one_step run as u eu; obtain rfl := ok_injective eu
  one_step run as u eu; obtain rfl := ok_injective eu
  one_step run as u eu; obtain rfl := ok_injective eu
  past run as a ea
  one_step run as u eu; obtain rfl := ok_injective eu
  past run as b eb
  one_step run as q eq_
  obtain ⟨o,rest⟩ := q
  past run as old eo
  obtain rfl := context_ok eo
  have sa := Usize.checked_add_bv_spec off (UScalar.cast .Usize t.old_offset)
  have sb := Usize.checked_add_bv_spec a width
  rw [context_ok ea] at sa; rw [context_ok eb] at sb
  dsimp only at sa sb
  rw [big32] at sa
  refine ⟨n,a,b,old,?_⟩
  obtain ⟨from_,to_,kind⟩ := t
  dsimp only at sa ⊢
  cases kind with
  | Abs field =>
    simp only [bind_ok,Bool.false_eq_true,ite_false] at run
    one_step run as at5 e5
    one_step run as big e6
    dsimp only at run
    one_step run as q cut
    obtain ⟨s0,back⟩ := q
    one_step run as s1 copy
    obtain ⟨p,q,is⟩ := tail_sound run
    rw [big32] at p q
    exact ⟨big,rest,en,sa.2.1,by omega,eq_,p,by omega,by unfold Holds; dsimp only; rw [is]; exact copied_sound cut copy,_,e5,e6⟩
  | Pc field =>
    simp only [bind_ok,Bool.false_eq_true,ite_false] at run
    one_step run as at5 e5
    one_step run as big e6
    dsimp only at run
    one_step run as o eo
    past run as v ev
    obtain ⟨p,q,is⟩ := tail_sound run
    rw [big32] at p q
    have : o = some v := by
      cases o with
      | none =>
        exfalso; simp [core.option.Option.Insts.AnyhowContextTNever.with_context] at ev
      | some _ => simpa [core.option.Option.Insts.AnyhowContextTNever.with_context] using ev
    exact ⟨big,rest,en,sa.2.1,by omega,eq_,p,by omega,by unfold Holds; dsimp only; rw [is]; exact ⟨old,rfl,this ▸ eo⟩,_,e5,e6⟩
  | Fixed field =>
    simp only [bind_ok,ite_true] at run
    one_step run as g eg
    by_cases fixed : UScalar.cast .Usize from_ = UScalar.cast .Usize to_
    case neg =>
      exfalso
      obtain rfl : true = g := by simpa [anyhow.__private.not,Bool.Insts.Anyhow__privateNotBool.not,fixed] using eg
      simp only [ite_true] at run
      one_step run as _ _u; one_step run as _ _u
      simp at run
    obtain rfl : false = g := by simpa [anyhow.__private.not,Bool.Insts.Anyhow__privateNotBool.not,fixed] using eg
    have stays : from_.val = to_.val := by rw [← big32 from_,← big32 to_,fixed]
    simp only [Bool.false_eq_true,ite_false] at run
    one_step run as at5 e5
    one_step run as big e6
    one_step run as q cut
    obtain ⟨s0,back⟩ := q
    one_step run as s1 copy
    obtain ⟨p,q,is⟩ := tail_sound run
    rw [big32] at p q
    exact ⟨big,rest,en,sa.2.1,by omega,eq_,p,by omega,by unfold Holds; dsimp only; rw [is]; exact ⟨stays,copied_sound cut copy⟩,_,e5,e6⟩
  | Branch26 link =>
    simp only [bind_ok,ite_true] at run
    one_step run as g eg
    by_cases fixed : UScalar.cast .Usize from_ = UScalar.cast .Usize to_
    case neg =>
      exfalso
      obtain rfl : true = g := by simpa [anyhow.__private.not,Bool.Insts.Anyhow__privateNotBool.not,fixed] using eg
      simp only [ite_true] at run
      one_step run as _ _u; one_step run as _ _u
      simp at run
    obtain rfl : false = g := by simpa [anyhow.__private.not,Bool.Insts.Anyhow__privateNotBool.not,fixed] using eg
    have stays : from_.val = to_.val := by rw [← big32 from_,← big32 to_,fixed]
    simp only [Bool.false_eq_true,ite_false] at run
    one_step run as at5 e5
    one_step run as big e6
    one_step run as machine _u
    one_step run as u _u
    one_step run as u _u
    one_step run as u _u
    one_step run as u _u
    cases u with
    | true =>
      exfalso
      simp only [ite_true] at run
      one_step run as _ _u; one_step run as _ _u
      simp at run
    | false =>
      simp only [Bool.false_eq_true,ite_false] at run
      one_step run as expected _u
      one_step run as word ew
      past run as x ex
      have ew' : word = .Ok x := by
        cases word with
        | Ok y => simpa [core.result.Result.Insts.AnyhowContext.context] using ex
        | Err _ => exfalso; simp [core.result.Result.Insts.AnyhowContext.context] at ex
      have held := word_of (ew' ▸ ew)
      one_step run as u eu; obtain rfl := ok_injective eu
      one_step run as word' _u
      past run as y _u
      one_step run as u _u
      one_step run as u _u
      one_step run as u _u
      one_step run as u _u
      cases u with
      | true =>
        exfalso
        simp only [ite_true] at run
        one_step run as _ _u; one_step run as _ _u
        simp at run
      | false =>
        simp only [Bool.false_eq_true,ite_false] at run
        one_step run as u eu; obtain rfl := ok_injective eu
        one_step run as u eu; obtain rfl := ok_injective eu
        obtain ⟨p,q,is⟩ := tail_sound run
        rw [big32] at p q
        have four : old.val.length = 4 := by rw [← held]; exact x.property
        exact ⟨big,rest,en,sa.2.1,by omega,eq_,p,by omega,by unfold Holds; dsimp only; rw [is,four,← held]; exact ⟨stays,word_kept x⟩,_,e5,e6⟩

end

#print axioms output_exact
#print axioms slot_exact
#print axioms repair_exact
#print axioms window_exact
#print axioms resized_exact
#print axioms gaps_exact
#print axioms section_sound
#print axioms resized_fields
#print axioms transplant_sound

end PlanSections
