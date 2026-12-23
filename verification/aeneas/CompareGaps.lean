import Straight
import WindowGaps
import InputPatchCompare

/-! Comparing a contribution with the old output around its relocation windows. -/
open Aeneas Aeneas.Std Result ControlFlow bald_input_patch_compare WindowGaps
open core.iter.traits.iterator
namespace CompareGaps
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev View := bald_input_patch_spans.union.WindowView
abbrev Window := bald_input_patch_spans.PatchWindow
abbrev Copy := bald_input_patch_spans.GapCopy
def num (w : Window) : Nat × Nat := (w.start.val,w.end.val)

/-- The windows that a view gives, by index. -/
def Shows (v : View) (l : Windows) : Prop :=
  (∃ n, bald_input_patch_spans.union.WindowView.len v = ok n ∧ n.val = l.length) ∧
  ∀ i : Std.Usize, ∃ o, bald_input_patch_spans.union.WindowView.get v i = ok o ∧ o.map num = l[i.val]?

abbrev call := bald_input_patch_spans.union.WindowView.iter.closure.Insts.CoreOpsFunctionFnMutTupleUsizePatchWindow
abbrev windows := IteratorMap (IteratorRange core.iter.range.StepUsize) call

theorem walk {v : View} {l : Windows} (h : Shows v l) :
    ∃ it ws, bald_input_patch_spans.union.WindowView.iter v = ok it ∧ windows.Yields it ws ∧ ws.map num = l := by
  obtain ⟨n,len,all⟩ := h.1
  have gives : Gives call v num l := by
    intro i x
    obtain ⟨o,run,is⟩ := h.2 i
    rw [List.getElem?_eq_getElem x] at is
    obtain ⟨w,rfl,e⟩ := Option.map_eq_some_iff.mp is
    exact ⟨w,(Straight.pass run _).trans (Straight.pass (x := w) rfl _),e⟩
  obtain ⟨ws,run,are⟩ := listed gives n all
  exact ⟨_,ws,(Straight.pass len _).trans rfl,run,are⟩

/-- The gap holds different bytes. -/
def differs (input out : Slice Std.U8) (g : Nat × Nat) : Bool := decide (input.val.slice g.1 g.2 ≠ out.val.slice g.1 g.2)

private theorem array {n : Std.Usize} (a b : Std.Array Std.U8 n) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b = ok (decide (a.val = b.val)) := by
  have eq := core.slice.cmp.PartialEqSlice.eq_u8 a.to_slice b.to_slice
  simp only [core.array.equality.PartialEqArray.eq,core.slice.cmp.PartialEqSlice.eq,
    Array.val_to_slice,Array.length_to_slice,ite_true] at eq ⊢
  rw [ite_eq_left (show a.length = b.length from a.property.trans b.property.symm)]
  refine eq.trans (congrArg ok ?_)
  rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_iff]
  exact (List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h)).eq_iff

theorem slices (a b : Slice Std.U8) : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b = ok (decide (a.val = b.val)) := by
  rw [core.slice.cmp.PartialEqSlice.eq_u8]
  refine congrArg ok ?_
  rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_iff]
  exact (List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h)).eq_iff

theorem equal_exact (a b : Slice Std.U8) : equal_gap a b = ok (decide (a.val = b.val)) := by
  unfold equal_gap
  by_cases x : a.len = 8#usize <;> by_cases y : b.len = 8#usize <;>
    simp only [core.array.TryFromSharedArraySlice.try_from,x,y,↓reduceDIte,bind_ok,array,Array.from_val,slices]

/-- Reading the same range of both sides and comparing it. -/
theorem compare (input out : Slice Std.U8) (len : Nat) (inp : input.val.length = len) (outp : out.val.length = len)
    (a b : Std.Usize) (le : a.val ≤ b.val) (top : b.val ≤ len) :
    ∃ s t, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) input ⟨a,b⟩ = ok s ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out ⟨a,b⟩ = ok t ∧
      equal_gap s t = ok (!differs input out (a.val,b.val)) := by
  obtain ⟨s,cut,sv,_⟩ := Straight.result (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨a,b⟩ input le (by change b.val ≤ input.val.length; omega))
  obtain ⟨t,cut',tv,_⟩ := Straight.result (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨a,b⟩ out le (by change b.val ≤ out.val.length; omega))
  refine ⟨s,t,cut,cut',?_⟩
  rw [equal_exact,sv,tv]; simp [differs]

theorem highest (a b : Std.Usize) (h : a.val ≤ b.val) : core.cmp.impls.OrdUsize.max a b = b := by
  apply UScalar.eq_of_val_eq
  simp only [core.cmp.impls.OrdUsize.max]
  split <;> simp_all; omega

theorem matches_loop (input out : Slice Std.U8) (len : Nat) (inp : input.val.length = len) (outp : out.val.length = len)
    {it : core.iter.adapters.map.Map (core.ops.range.Range Std.Usize) View} {ws : List Window} (run : windows.Yields it ws)
    (at_ : Std.Usize) (order : Ordered len at_.val (ws.map num)) :
    matches_output_loop it input out at_ = ok ((gaps len at_.val (ws.map num)).filter (differs input out)).isEmpty := by
  induction run generalizing at_ with
  | @nil it t stop =>
    have low : at_.val ≤ len := order
    obtain ⟨s,cut,sv,_⟩ := Straight.result (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨at_⟩ input (by change at_.val ≤ input.val.length; omega))
    obtain ⟨t',cut',tv,_⟩ := Straight.result (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨at_⟩ out (by change at_.val ≤ out.val.length; omega))
    have body : matches_output_loop.body input out it at_ = ok (done (decide (s.val = t'.val))) := by
      unfold matches_output_loop.body
      refine (Straight.pass stop _).trans ?_
      refine (Straight.pass cut _).trans ?_
      refine (Straight.pass cut' _).trans ?_
      exact (Straight.pass (slices _ _) _).trans rfl
    rw [matches_output_loop,loop.eq_1]
    simp only [body,uncurry,bind_ok]
    congr 1
    have whole (x : Slice Std.U8) (h : x.val.length = len) : x.val.slice at_.val len = x.val.drop at_.val := by
      simp only [List.slice]; exact List.take_of_length_le (by simp; omega)
    rw [sv,tv]
    change decide (input.val.drop at_.val = out.val.drop at_.val) = _
    simp only [List.map_nil,gaps]
    by_cases c : at_.val < len
    · rw [ite_eq_left c]
      by_cases e : input.val.drop at_.val = out.val.drop at_.val <;> simp [differs,whole,inp,outp,e]
    · rw [ite_eq_right c,List.drop_eq_nil_of_le (by omega),List.drop_eq_nil_of_le (by omega)]; rfl
  | @cons it t v ws step _ ih =>
    obtain ⟨lo,hi,order⟩ := order
    have lo : at_.val ≤ v.start.val := lo
    have hi : v.start.val ≤ v.end.val := hi
    have top : v.end.val ≤ len := ordered_le order
    have next := highest at_ v.end (by omega)
    rw [matches_output_loop,loop.eq_1]
    simp only [List.map_cons,gaps]
    by_cases c : at_.val < v.start.val
    · obtain ⟨a,b,cut,cut',same⟩ := compare input out len inp outp at_ v.start lo (by omega)
      have c' : at_.val < (num v).1 := c
      rw [ite_eq_left c',List.filter_cons]
      cases d : differs input out (at_.val,(num v).1) with
      | true =>
        have d' : differs input out (at_.val,v.start.val) = true := d
        have body : matches_output_loop.body input out it at_ = ok (done false) := by
          unfold matches_output_loop.body
          refine (Straight.pass step _).trans ?_
          refine (ite_eq_left (show v.start > at_ from c)).trans ?_
          refine (Straight.pass cut _).trans ?_
          refine (Straight.pass cut' _).trans ?_
          rw [d'] at same
          exact (Straight.pass same _).trans rfl
        simp only [body,uncurry,bind_ok,ite_true,List.isEmpty_cons]
      | false =>
        have d' : differs input out (at_.val,v.start.val) = false := d
        have body : matches_output_loop.body input out it at_ = ok (cont (t,v.end)) := by
          unfold matches_output_loop.body
          refine (Straight.pass step _).trans ?_
          refine (ite_eq_left (show v.start > at_ from c)).trans ?_
          refine (Straight.pass cut _).trans ?_
          refine (Straight.pass cut' _).trans ?_
          rw [d'] at same
          refine (Straight.pass same _).trans ?_
          change (do let at1 ← lift (core.cmp.impls.OrdUsize.max at_ v.end); ok (cont (t,at1))) = _
          rw [next]; exact Straight.pass (x := v.end) rfl _
        simp only [body,uncurry,bind_ok,Bool.false_eq_true,ite_false]
        exact ih v.end order
    · have c' : ¬ at_.val < (num v).1 := c
      rw [ite_eq_right c']
      have body : matches_output_loop.body input out it at_ = ok (cont (t,v.end)) := by
        unfold matches_output_loop.body
        refine (Straight.pass step _).trans ?_
        refine (ite_eq_right (show ¬ v.start > at_ from c)).trans ?_
        rw [next]; exact Straight.pass (x := v.end) rfl _
      simp only [body,uncurry,bind_ok]
      exact ih v.end order

abbrev chained := IteratorChain windows (IteratorIntoIterArray Window 1#usize)

/-- A copied gap: where it starts and ends in the input, and where it starts in the output. -/
def copy (c : Copy) : Nat × Nat × Nat := (c.input_start.val,c.input_end.val,c.output_start.val)
def moved (g : Nat × Nat) : Nat × Nat × Nat := (g.1,g.2,g.1)

theorem changed_loop (input out : Slice Std.U8) (len : Nat) (inp : input.val.length = len) (outp : out.val.length = len)
    {it : core.iter.adapters.chain.Chain (core.iter.adapters.map.Map (core.ops.range.Range Std.Usize) View) (core.array.iter.IntoIter Window 1#usize)}
    {ws : List Window} (run : chained.Yields it ws) (at_ : Std.Usize) (copies : alloc.vec.Vec Copy) (few : copies.val.length ≤ 8)
    (order : Ordered len at_.val (ws.map num)) (last : at_.val = len ∨ ∃ l, ws.map num = l ++ [(len,len)]) :
    ∃ o, changed_gaps_loop it input out copies at_ = ok o ∧
      o.map (fun v => v.val.map copy) =
        if copies.val.length + ((gaps len at_.val (ws.map num)).filter (differs input out)).length ≤ 8 then
          some (copies.val.map copy ++ ((gaps len at_.val (ws.map num)).filter (differs input out)).map moved) else none := by
  induction run generalizing at_ copies with
  | @nil it t stop =>
    have body : changed_gaps_loop.body input out it copies at_ = ok (done (some copies)) := by
      unfold changed_gaps_loop.body
      exact (Straight.pass stop _).trans rfl
    refine ⟨some copies,?_,?_⟩
    · rw [changed_gaps_loop,loop.eq_1]
      simp only [body,uncurry,bind_ok]
    · have full : at_.val = len := last.resolve_right fun ⟨l,h⟩ => by simp at h
      simp [gaps,full,few]
  | @cons it t v ws step _ ih =>
    obtain ⟨lo,hi,order⟩ := order
    have lo : at_.val ≤ v.start.val := lo
    have hi : v.start.val ≤ v.end.val := hi
    have top : v.end.val ≤ len := ordered_le order
    have next := highest at_ v.end (by omega)
    have last : v.end.val = len ∨ ∃ l, ws.map num = l ++ [(len,len)] := by
      rcases last with h | ⟨l,h⟩
      · left; omega
      · cases l with
        | nil => rw [List.nil_append,List.map_cons] at h; exact .inl (congrArg Prod.snd (List.cons.inj h).1)
        | cons w l => rw [List.cons_append,List.map_cons] at h; exact .inr ⟨l,(List.cons.inj h).2⟩
    rw [changed_gaps_loop,loop.eq_1]
    simp only [List.map_cons,gaps]
    by_cases c : at_.val < v.start.val
    · obtain ⟨a,b,cut,cut',same⟩ := compare input out len inp outp at_ v.start lo (by omega)
      have c' : at_.val < (num v).1 := c
      rw [ite_eq_left c',List.filter_cons]
      cases d : differs input out (at_.val,(num v).1) with
      | true =>
        have d' : differs input out (at_.val,v.start.val) = true := d
        rw [d'] at same
        rw [ite_eq_left rfl]
        by_cases full : copies.val.length = 8
        · have body : changed_gaps_loop.body input out it copies at_ = ok (done none) := by
            unfold changed_gaps_loop.body
            refine (Straight.pass step _).trans ?_
            refine (ite_eq_left (show v.start > at_ from c)).trans ?_
            refine (Straight.pass cut _).trans ?_
            refine (Straight.pass cut' _).trans ?_
            refine (Straight.pass same _).trans ?_
            exact ite_eq_left (show copies.len = 8#usize from UScalar.eq_of_val_eq full)
          refine ⟨none,by simp only [body,uncurry,bind_ok],?_⟩
          rw [ite_eq_right (by rw [List.length_cons]; omega)]; rfl
        · obtain ⟨more,push,mv⟩ := Straight.result (alloc.vec.Vec.push_spec copies (⟨at_,v.start,at_⟩ : Copy) (by scalar_tac))
          have body : changed_gaps_loop.body input out it copies at_ = ok (cont (t,more,v.end)) := by
            unfold changed_gaps_loop.body
            refine (Straight.pass step _).trans ?_
            refine (ite_eq_left (show v.start > at_ from c)).trans ?_
            refine (Straight.pass cut _).trans ?_
            refine (Straight.pass cut' _).trans ?_
            refine (Straight.pass same _).trans ?_
            refine (ite_eq_right (show ¬ copies.len = 8#usize from fun h => full (congrArg UScalar.val h))).trans ?_
            refine (Straight.pass push _).trans ?_
            rw [next]; exact Straight.pass (x := v.end) rfl _
          have size : more.val.length = copies.val.length + 1 := by rw [mv]; simp
          obtain ⟨o,go,is⟩ := ih v.end more (by omega) order last
          refine ⟨o,by simp only [body,uncurry,bind_ok]; exact go,?_⟩
          rw [is,size,mv,List.length_cons]
          simp only [List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.singleton_append]
          rw [Nat.add_assoc,Nat.add_comm 1]
          rfl
      | false =>
        have d' : differs input out (at_.val,v.start.val) = false := d
        rw [d'] at same
        have body : changed_gaps_loop.body input out it copies at_ = ok (cont (t,copies,v.end)) := by
          unfold changed_gaps_loop.body
          refine (Straight.pass step _).trans ?_
          refine (ite_eq_left (show v.start > at_ from c)).trans ?_
          refine (Straight.pass cut _).trans ?_
          refine (Straight.pass cut' _).trans ?_
          refine (Straight.pass same _).trans ?_
          change (do let at1 ← lift (core.cmp.impls.OrdUsize.max at_ v.end); ok (cont (t,copies,at1))) = _
          rw [next]; exact Straight.pass (x := v.end) rfl _
        obtain ⟨o,go,is⟩ := ih v.end copies few order last
        exact ⟨o,by simp only [body,uncurry,bind_ok]; exact go,by rw [ite_eq_right Bool.false_ne_true]; exact is⟩
    · have c' : ¬ at_.val < (num v).1 := c
      rw [ite_eq_right c']
      have body : changed_gaps_loop.body input out it copies at_ = ok (cont (t,copies,v.end)) := by
        unfold changed_gaps_loop.body
        refine (Straight.pass step _).trans ?_
        refine (ite_eq_right (show ¬ v.start > at_ from c)).trans ?_
        rw [next]; exact Straight.pass (x := v.end) rfl _
      obtain ⟨o,go,is⟩ := ih v.end copies few order last
      exact ⟨o,by simp only [body,uncurry,bind_ok]; exact go,is⟩

/-- The new and old bytes of the section, if it was placed at its own size and both ranges exist. -/
def placed (sec : bald_input_fingerprint.SecFp) (data : Slice Std.U8) (job : Option (Std.U64 × Std.U64)) (output : Slice Std.U8)
    (input out : Slice Std.U8) : Prop :=
  ∃ off size, job = some (off,size) ∧ size.val = sec.body.len.val ∧ sec.body.offset.val + sec.body.len.val ≤ data.val.length ∧
    off.val + sec.body.len.val ≤ output.val.length ∧
    input.val = data.val.slice sec.body.offset.val (sec.body.offset.val + sec.body.len.val) ∧
    out.val = output.val.slice off.val (off.val + sec.body.len.val)

theorem range (s : Slice Std.U8) (a b : Std.Usize) (h : a.val ≤ b.val) :
    (b.val ≤ s.val.length ∧ ∃ t : Slice Std.U8, core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s ⟨a,b⟩ = ok (some t) ∧
      t.val = s.val.slice a.val b.val ∧ t.val.length = b.val - a.val) ∨
    (s.val.length < b.val ∧ core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s ⟨a,b⟩ = ok none) := by
  change (_ ∧ ∃ t : Slice Std.U8, core.slice.index.SliceIndexRangeUsizeSlice.get ⟨a,b⟩ s = _ ∧ _) ∨ (_ ∧ core.slice.index.SliceIndexRangeUsizeSlice.get ⟨a,b⟩ s = _)
  unfold core.slice.index.SliceIndexRangeUsizeSlice.get
  by_cases top : b.val ≤ s.val.length
  · exact .inl ⟨top,_,ite_eq_left ⟨h,top⟩,by simp,by simp [List.slice]; omega⟩
  · exact .inr ⟨by omega,ite_eq_right fun c => top c.2⟩

theorem sized (len : Std.Usize) (size : Std.U64) : (size = UScalar.cast .U64 len) ↔ size.val = len.val := by
  have small : len.val < 2 ^ 64 := by
    have := len.bv.isLt
    have two : len.val < 2 ^ System.Platform.numBits := this
    rcases System.Platform.numBits_eq with h | h <;> rw [h] at two <;> omega
  have v : (UScalar.cast .U64 len).val = len.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt small
  constructor
  · intro h; rw [h,v]
  · intro h; exact UScalar.eq_of_val_eq (h.trans v.symm)

def both {A : Type} (a b : Option (Slice Std.U8)) (missing : Result A) (next : Slice Std.U8 → Slice Std.U8 → Result A) : Result A :=
  match a with
  | none => missing
  | some x => match b with
    | none => missing
    | some y => next x y

/-- Where both comparisons look for the bytes: both find them, or neither does. -/
theorem find (sec : bald_input_fingerprint.SecFp) (data : Slice Std.U8) (job : Option (Std.U64 × Std.U64)) (output : Slice Std.U8) (v : View)
    (bound : sec.body.offset.val + sec.body.len.val ≤ Std.Usize.max) :
    (∃ input out, placed sec data job output input out ∧ input.val.length = sec.body.len.val ∧ out.val.length = sec.body.len.val ∧
      (matches_output v sec data job none output = do
        let it ← bald_input_patch_spans.union.WindowView.iter v
        matches_output_loop it input out 0#usize) ∧
      (changed_gaps v sec data job output = do
        let it ← bald_input_patch_spans.union.WindowView.iter v
        changed_gaps_loop ⟨some it,⟨[⟨sec.body.len,sec.body.len⟩]⟩⟩ input out (alloc.vec.Vec.new Copy) 0#usize)) ∨
    ((∀ input out, ¬ placed sec data job output input out) ∧ matches_output v sec data job none output = ok false ∧
      changed_gaps v sec data job output = ok none) := by
  cases job with
  | none =>
    refine .inr ⟨fun _ _ ⟨_,_,h,_⟩ => by simp at h,?_,?_⟩
    · simp only [matches_output,core.option.Option.filter,bind_ok]
    · simp only [changed_gaps,core.option.Option.filter,bind_ok,core.option.Try.branch,core.option.FromResidual.from_residual]
  | some p =>
  obtain ⟨off,size⟩ := p
  by_cases wide : size.val = sec.body.len.val
  swap
  · have wide' := mt (sized sec.body.len size).mp wide
    refine .inr ⟨fun _ _ ⟨_,_,h,e,_⟩ => by simp at h; obtain ⟨rfl,rfl⟩ := h; exact wide e,?_,?_⟩
    · simp only [matches_output,core.option.Option.filter,bind_ok,matches_output.closure.Insts.CoreOpsFunctionFnOnceTupleShared8Shared6PairU64U64Bool.call_once,
        lift,uncurry,wide',decide_false,Bool.false_eq_true,ite_false]
    · simp only [changed_gaps,core.option.Option.filter,bind_ok,changed_gaps.closure.Insts.CoreOpsFunctionFnOnceTupleShared7Shared5PairU64U64Bool.call_once,
        lift,uncurry,wide',decide_false,Bool.false_eq_true,ite_false,core.option.Try.branch,core.option.FromResidual.from_residual]
  have wide' := (sized sec.body.len size).mpr wide
  obtain ⟨stop,add,wadd,sv⟩ := Straight.plusSize sec.body.offset sec.body.len bound
  have checked : Std.Usize.checked_add sec.body.offset sec.body.len = some stop := by
    have spec := Std.Usize.checked_add_bv_spec sec.body.offset sec.body.len
    cases e : Std.Usize.checked_add sec.body.offset sec.body.len with
    | none => rw [e] at spec; have spec : _ > Std.Usize.max := spec; omega
    | some z => rw [e] at spec; exact congrArg some (UScalar.eq_of_val_eq (spec.2.1.trans sv.symm))
  have start : core.option.Option.filter matches_output.closure.Insts.CoreOpsFunctionFnOnceTupleShared8Shared6PairU64U64Bool (some (off,size)) sec.body.len =
      ok (some (off,size)) := by
    simp only [core.option.Option.filter,bind_ok,matches_output.closure.Insts.CoreOpsFunctionFnOnceTupleShared8Shared6PairU64U64Bool.call_once,
      lift,uncurry,wide',decide_true,ite_true]
  have start' : core.option.Option.filter changed_gaps.closure.Insts.CoreOpsFunctionFnOnceTupleShared7Shared5PairU64U64Bool (some (off,size)) sec.body.len =
      ok (some (off,size)) := by
    simp only [core.option.Option.filter,bind_ok,changed_gaps.closure.Insts.CoreOpsFunctionFnOnceTupleShared7Shared5PairU64U64Bool.call_once,
      lift,uncurry,wide',decide_true,ite_true]
  have lost (h : ¬ (sec.body.offset.val + sec.body.len.val ≤ data.val.length ∧ off.val + sec.body.len.val ≤ output.val.length)) :
      ∀ input out, ¬ placed sec data (some (off,size)) output input out := fun _ _ ⟨_,_,e,_,a,b,_⟩ => by
    simp at e; obtain ⟨rfl,rfl⟩ := e; exact h ⟨a,b⟩
  have far : output.val.length ≤ Std.Usize.max := output.property
  obtain ⟨r,conv,yes,no⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec off)
  -- The old bytes, as each walk finds them.
  obtain ⟨o,seen,seen',is⟩ : ∃ o : Option (Slice Std.U8),
      (do
        let o2 ← core.result.Result.ok r
        core.option.Option.and_then matches_output.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionShared6SliceU8 o2 (output,sec.body.len)) = ok o ∧
      (∀ next : Slice Std.U8 → Result (Option (alloc.vec.Vec Copy)), (do
        let o3 ← core.result.Result.ok r
        let cf3 ← core.option.Try.branch o3
        match cf3 with
        | .Continue val3 => do
          let cf4 ← core.option.Try.branch (Std.Usize.checked_add val3 sec.body.len)
          match cf4 with
          | .Continue val4 => do
            let o5 ← core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) output ⟨val3,val4⟩
            let cf5 ← core.option.Try.branch o5
            match cf5 with
            | .Continue val5 => next val5
            | .Break residual => core.option.FromResidual.from_residual (alloc.vec.Vec Copy) residual
          | .Break residual => core.option.FromResidual.from_residual (alloc.vec.Vec Copy) residual
        | .Break residual => core.option.FromResidual.from_residual (alloc.vec.Vec Copy) residual) = match o with | none => ok none | some t => next t) ∧
      (off.val + sec.body.len.val ≤ output.val.length ∧ (∃ t, o = some t ∧ t.val = output.val.slice off.val (off.val + sec.body.len.val) ∧
          t.val.length = sec.body.len.val) ∨ ¬ off.val + sec.body.len.val ≤ output.val.length ∧ o = none) := by
    by_cases fits : off.val ≤ Std.Usize.max
    swap
    · obtain rfl := no (by omega)
      exact ⟨none,by simp only [core.result.Result.ok,bind_ok,core.option.Option.and_then],
        fun _ => by simp only [core.result.Result.ok,bind_ok,bind_tc_ok,core.option.Try.branch,core.option.FromResidual.from_residual],.inr ⟨by omega,rfl⟩⟩
    obtain ⟨at_,rfl,av⟩ := yes fits
    have spec := Std.Usize.checked_add_bv_spec at_ sec.body.len
    cases e : Std.Usize.checked_add at_ sec.body.len with
    | none =>
      rw [e] at spec
      have spec : at_.val + sec.body.len.val > Std.Usize.max := spec
      exact ⟨none,by simp only [core.result.Result.ok,bind_ok,core.option.Option.and_then,lift,uncurry,e,core.option.Try.branch,core.option.FromResidual.from_residual,
          matches_output.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionShared6SliceU8.call_once],
        fun _ => by simp only [core.result.Result.ok,bind_ok,bind_tc_ok,e,core.option.Try.branch,core.option.FromResidual.from_residual],.inr ⟨by omega,rfl⟩⟩
    | some z =>
      rw [e] at spec
      have zv : z.val = at_.val + sec.body.len.val := spec.2.1
      rcases range output at_ z (by omega) with ⟨top,t,get,tv,tl⟩ | ⟨top,get⟩
      · refine ⟨some t,by simp only [core.result.Result.ok,bind_ok,core.option.Option.and_then,lift,uncurry,e,core.option.Try.branch,get,
            matches_output.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionShared6SliceU8.call_once],
          fun _ => by simp only [core.result.Result.ok,bind_ok,bind_tc_ok,e,core.option.Try.branch,get],.inl ⟨by omega,t,rfl,?_,by omega⟩⟩
        rw [tv,zv,av]
      · exact ⟨none,by simp only [core.result.Result.ok,bind_ok,core.option.Option.and_then,lift,uncurry,e,core.option.Try.branch,get,
            matches_output.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionShared6SliceU8.call_once],
          fun _ => by simp only [core.result.Result.ok,bind_ok,bind_tc_ok,e,core.option.Try.branch,get,core.option.FromResidual.from_residual],.inr ⟨by omega,rfl⟩⟩
  obtain ⟨o',get,first,second⟩ : ∃ o' : Option (Slice Std.U8),
      core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) data ⟨sec.body.offset,stop⟩ = ok o' ∧
      (sec.body.offset.val + sec.body.len.val ≤ data.val.length → ∃ t, o' = some t ∧
        t.val = data.val.slice sec.body.offset.val (sec.body.offset.val + sec.body.len.val) ∧ t.val.length = sec.body.len.val) ∧
      (¬ sec.body.offset.val + sec.body.len.val ≤ data.val.length → o' = none) := by
    rcases range data sec.body.offset stop (by omega) with ⟨top,t,get,tv,tl⟩ | ⟨top,get⟩
    · exact ⟨some t,get,fun _ => ⟨t,rfl,by rw [tv,sv],by omega⟩,fun h => absurd (by omega) h⟩
    · exact ⟨none,get,fun h => by omega,fun _ => rfl⟩
  have m : matches_output v sec data (some (off,size)) none output = both o' o (ok false) (fun input out => do
      let it ← bald_input_patch_spans.union.WindowView.iter v
      matches_output_loop it input out 0#usize) := by
    unfold matches_output
    refine (Straight.pass start _).trans ?_
    refine (Straight.pass (x := stop) (by first | exact add | exact congrArg ok wadd) _).trans ?_
    refine (Straight.pass get _).trans ?_
    refine (Straight.pass conv _).trans ?_
    cases r with
    | Ok a =>
      refine (Straight.pass (x := some a) rfl _).trans ?_
      refine (Straight.pass (x := o) ?_ _).trans ?_
      · exact (Straight.pass (x := some a) rfl _).symm.trans seen
      · cases o' <;> cases o <;> rfl
    | Err a =>
      refine (Straight.pass (x := none) rfl _).trans ?_
      refine (Straight.pass (x := o) ?_ _).trans ?_
      · exact (Straight.pass (x := none) rfl _).symm.trans seen
      · cases o' <;> cases o <;> rfl
  have c : changed_gaps v sec data (some (off,size)) output = both o' o (ok none) (fun input out => do
      let it ← bald_input_patch_spans.union.WindowView.iter v
      changed_gaps_loop ⟨some it,⟨[⟨sec.body.len,sec.body.len⟩]⟩⟩ input out (alloc.vec.Vec.new Copy) 0#usize) := by
    unfold changed_gaps
    refine (Straight.pass start' _).trans ?_
    refine (Straight.pass (x := core.ops.control_flow.ControlFlow.Continue (off,size)) rfl _).trans ?_
    refine (Straight.pass (x := some stop) (congrArg ok checked) _).trans ?_
    refine (Straight.pass (x := core.ops.control_flow.ControlFlow.Continue stop) rfl _).trans ?_
    refine (Straight.pass get _).trans ?_
    cases o' with
    | none => exact (Straight.pass (x := core.ops.control_flow.ControlFlow.Break none) rfl _).trans rfl
    | some input =>
      refine (Straight.pass (x := core.ops.control_flow.ControlFlow.Continue input) rfl _).trans ?_
      refine (Straight.pass conv _).trans ?_
      refine Eq.trans ?_ (seen' fun out => do
          let it ← bald_input_patch_spans.union.WindowView.iter v
          changed_gaps_loop ⟨some it,⟨[⟨sec.body.len,sec.body.len⟩]⟩⟩ input out (alloc.vec.Vec.new Copy) 0#usize)
      simp only [lift,bind_ok,bind_tc_ok,Iterator.chain.default,core.array.iter.IntoIter.into_iter]
      rfl
  by_cases a : sec.body.offset.val + sec.body.len.val ≤ data.val.length
  swap
  · obtain rfl := second a
    exact .inr ⟨lost fun h => a h.1,m,c⟩
  obtain ⟨input,rfl,iv,il⟩ := first a
  rcases is with ⟨b,out,rfl,ov,ol⟩ | ⟨b,rfl⟩
  · exact .inl ⟨input,out,⟨off,size,rfl,wide,a,b,iv,ov⟩,il,ol,m,c⟩
  · exact .inr ⟨lost fun h => b h.2,m,c⟩

/-- What a comparison says, with its gaps as numbers. -/
inductive Verdict where
  | unchanged
  | changed
  | gaps (l : List (Nat × Nat × Nat))

def read : Comparison → Verdict
  | .Unchanged => .unchanged
  | .Changed => .changed
  | .Gaps v => .gaps (v.val.map copy)

/-- The gaps around the windows whose bytes differ. -/
def differing (input out : Slice Std.U8) (l : Windows) : Windows := (gaps input.val.length 0 l).filter (differs input out)

/-- A section that is not at its own size in both files has changed. Otherwise it is unchanged exactly if no gap differs.
If gaps differ, they are listed exactly when the section is not executable, has more than one window and at most eight gaps differ. -/
theorem compare_output_exact (v : View) (sec : bald_input_fingerprint.SecFp) (data : Slice Std.U8) (job : Option (Std.U64 × Std.U64))
    (output : Slice Std.U8) (l : Windows) (shows : Shows v l) (order : Ordered sec.body.len.val 0 l)
    (bound : sec.body.offset.val + sec.body.len.val ≤ Std.Usize.max) :
    ∃ c, compare_output v sec data job none output = ok c ∧
      ((∀ input out, ¬ placed sec data job output input out) ∧ read c = .changed ∨
        ∃ input out, placed sec data job output input out ∧ read c =
          if differing input out l = [] then .unchanged
          else if sec.executable = false ∧ 1 < l.length ∧ (differing input out l).length ≤ 8 then .gaps ((differing input out l).map moved)
          else .changed) := by
  obtain ⟨n,count,all⟩ := id shows.1
  -- The two walks agree on which gaps differ.
  obtain ⟨m,o,run,run',spec⟩ : ∃ m o, matches_output v sec data job none output = ok m ∧ changed_gaps v sec data job output = ok o ∧
      ((∀ input out, ¬ placed sec data job output input out) ∧ m = false ∧ o = none ∨
        ∃ input out, placed sec data job output input out ∧ m = (differing input out l).isEmpty ∧
          o.map (fun v => v.val.map copy) = if (differing input out l).length ≤ 8 then some ((differing input out l).map moved) else none) := by
    rcases find sec data job output v bound with ⟨input,out,at_,il,ol,r1,r2⟩ | ⟨no,r1,r2⟩
    · obtain ⟨it,ws,iter,yields,are⟩ := walk shows
      have first := matches_loop input out _ il ol yields 0#usize (by rw [are]; exact order)
      have tail : (IteratorIntoIterArray Window 1#usize).Yields ⟨[⟨sec.body.len,sec.body.len⟩]⟩ [⟨sec.body.len,sec.body.len⟩] := Iterator.Yields.ofArray _ _
      have join : (ws ++ [(⟨sec.body.len,sec.body.len⟩ : Window)]).map num = l ++ [(sec.body.len.val,sec.body.len.val)] := by
        rw [List.map_append,are]; rfl
      obtain ⟨end_,same⟩ := closed order
      obtain ⟨o,go,is⟩ := changed_loop input out _ il ol (Iterator.Yields.chain yields tail) 0#usize (alloc.vec.Vec.new Copy) (by simp)
        (by rw [join]; exact end_) (.inr ⟨l,join⟩)
      refine ⟨_,o,r1.trans ((Straight.pass iter _).trans first),r2.trans ((Straight.pass iter _).trans go),.inr ⟨input,out,at_,?_,?_⟩⟩
      · rw [are,differing,il]; rfl
      · rw [is,join]
        change (if ([] : List Copy).length + ((gaps _ 0 _).filter _).length ≤ 8 then some ([].map copy ++ ((gaps _ 0 _).filter _).map moved) else none) = _
        rw [same,differing,il]; simp
    · exact ⟨_,_,r1,r2,.inl ⟨no,rfl,rfl⟩⟩
  have slow : (do
      let b ← matches_output v sec data job none output
      if b then ok Comparison.Unchanged else ok Comparison.Changed) = ok (if m then .Unchanged else .Changed) := by
    refine (Straight.pass run _).trans ?_
    cases m <;> rfl
  have one : (1#usize : Std.Usize).val = 1 := rfl
  by_cases quick : sec.executable = false ∧ 1 < l.length
  · obtain ⟨plain,many⟩ := quick
    have many' : n > 1#usize := by change 1 < n.val; omega
    have goes {c : Comparison} (h : (match (generalizing := false) o with
          | none => do
            let b ← matches_output v sec data job none output
            if b then ok Comparison.Unchanged else ok Comparison.Changed
          | some copies => do
            let b ← alloc.vec.Vec.is_empty copies
            if b then ok Comparison.Unchanged else ok (Comparison.Gaps copies)) = ok c) :
        compare_output v sec data job none output = ok c := by
      unfold compare_output
      rw [plain]
      refine (ite_eq_right Bool.false_ne_true).trans ?_
      refine (ite_eq_left rfl).trans ?_
      refine (Straight.pass count _).trans ?_
      refine (ite_eq_left many').trans ?_
      exact (Straight.pass run' _).trans h
    rcases spec with ⟨no,rfl,rfl⟩ | ⟨input,out,at_,rfl,is⟩
    · exact ⟨_,goes slow,.inl ⟨no,rfl⟩⟩
    · cases o with
      | none =>
        have large : ¬ (differing input out l).length ≤ 8 := fun h => by rw [ite_eq_left h] at is; simp at is
        have some_ : differing input out l ≠ [] := fun h => large (by rw [h]; decide)
        refine ⟨_,goes slow,.inr ⟨input,out,at_,?_⟩⟩
        rw [ite_eq_right (show ¬ (differing input out l).isEmpty = true by simpa using some_),ite_eq_right some_,ite_eq_right fun h => large h.2.2]; rfl
      | some copies =>
        have small : (differing input out l).length ≤ 8 := by by_contra h; rw [ite_eq_right h] at is; simp at is
        rw [ite_eq_left small] at is
        have is : copies.val.map copy = (differing input out l).map moved := Option.some.inj is
        have size : copies.val.length = (differing input out l).length := by simpa using congrArg List.length is
        by_cases none_ : differing input out l = []
        · refine ⟨.Unchanged,goes ?_,.inr ⟨input,out,at_,by rw [ite_eq_left none_]; rfl⟩⟩
          rw [none_] at size
          refine (Straight.pass (x := true) (by unfold alloc.vec.Vec.is_empty; exact congrArg ok (decide_eq_true size)) _).trans rfl
        · refine ⟨.Gaps copies,goes ?_,.inr ⟨input,out,at_,?_⟩⟩
          · have : copies.val.length ≠ 0 := by rw [size]; exact fun h => none_ (List.length_eq_zero_iff.mp h)
            refine (Straight.pass (x := false) (by unfold alloc.vec.Vec.is_empty; exact congrArg ok (decide_eq_false this)) _).trans rfl
          · rw [ite_eq_right none_,ite_eq_left ⟨plain,many,small⟩,← is]; rfl
  · have goes : compare_output v sec data job none output = ok (if m then .Unchanged else .Changed) := by
      unfold compare_output
      by_cases plain : sec.executable = false
      · rw [plain]
        refine (ite_eq_right Bool.false_ne_true).trans ?_
        refine (ite_eq_left rfl).trans ?_
        refine (Straight.pass count _).trans ?_
        refine (ite_eq_right (show ¬ n > 1#usize from fun h => quick ⟨plain,by have : 1 < n.val := h; omega⟩)).trans ?_
        exact slow
      · exact (ite_eq_left (by simpa using plain)).trans slow
    refine ⟨_,goes,?_⟩
    rcases spec with ⟨no,rfl,_⟩ | ⟨input,out,at_,rfl,_⟩
    · exact .inl ⟨no,rfl⟩
    · refine .inr ⟨input,out,at_,?_⟩
      by_cases none_ : differing input out l = []
      · rw [ite_eq_left none_,none_]; rfl
      · rw [ite_eq_right (show ¬ (differing input out l).isEmpty = true by simpa using none_),ite_eq_right none_,ite_eq_right fun h => quick ⟨h.1,h.2.1⟩]; rfl

/-- No gap differs exactly if every byte outside the windows is the same in both files. -/
theorem differing_none (input out : Slice Std.U8) (l : Windows) (order : Ordered input.val.length 0 l) :
    differing input out l = [] ↔ ∀ i, i < input.val.length → ¬ Inside l i → input.val[i]? = out.val[i]? :=
  same_bytes order _ _

#print axioms compare_output_exact
#print axioms differing_none

end CompareGaps
