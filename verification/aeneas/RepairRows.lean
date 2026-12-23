import LeFields
import OutputPatchValidate

/-! Code repairs are admitted exactly when each lies in a section and no two differ on a byte. -/
open Aeneas Aeneas.Std Result ControlFlow bald_output_patch_validate
open core.iter.traits.iterator
namespace RepairRows

set_option linter.unusedSimpArgs false

abbrev Write := bald_input_cache_patch.FieldWrite
abbrev Row := ValidatedWrite

def last (w : Write) : Nat := w.output_offset.val + w.width.val

/-- A repair which one section owns, of the kind the caller expects. -/
def Valid (limit : Nat) (strings : Bool) (sections : List (Std.Usize × Std.Usize)) (w : Write) : Prop :=
  (w.target = .SymbolName ↔ strings = true) ∧ 1 ≤ w.width.val ∧ w.width.val ≤ 8 ∧ (strings = true → w.width.val = 1) ∧
    last w ≤ limit ∧ ∃ r ∈ sections, r.1.val ≤ w.output_offset.val ∧ last w ≤ r.2.val

/-- The admitted form of a repair. -/
def Same (w : Write) (v : Row) : Prop :=
  v.output.start.val = w.output_offset.val ∧ v.output.end.val = last w ∧ v.bytes = core.num.U64.to_le_bytes w.value

def named : bald_input_cache_patch.FieldTarget → Bool
  | .SymbolName => true
  | .Section => false

theorem named_iff (t : bald_input_cache_patch.FieldTarget) : named t = true ↔ t = .SymbolName := by
  cases t <;> simp [named]

theorem target (t : bald_input_cache_patch.FieldTarget) :
    bald_input_cache_patch.FieldTarget.Insts.CoreCmpPartialEqFieldTarget.eq t .SymbolName = ok (named t) := by
  cases t <;> rfl

theorem owner (sections : Slice (Std.Usize × Std.Usize)) (O : Bool) (a b : Std.Usize) :
    ∃ rest, core.slice.iter.IteratorSliceIter.any
      (checked_writes.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2PairUsizeUsizeBool O) ⟨sections,0⟩ (a,b) =
        ok (sections.val.any fun r => decide (r.1.val ≤ a.val ∧ b.val ≤ r.2.val),rest) := by
  have rows := Iterator.Yields.ofSlice sections 0
  rw [List.drop_zero] at rows
  obtain ⟨rest,run,_⟩ := rows.any (checked_writes.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2PairUsizeUsizeBool O) (a,b)
    (fun r => decide (r.1.val ≤ a.val ∧ b.val ≤ r.2.val)) fun r _ => by
      obtain ⟨c,d⟩ := r
      by_cases h : c.val ≤ a.val
      · have h' : c <= a := h
        simp only [checked_writes.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2PairUsizeUsizeBool.call_mut,uncurry,h',h,ite_true,true_and]
        rfl
      · have h' : ¬ c <= a := h
        simp only [checked_writes.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2PairUsizeUsizeBool.call_mut,uncurry,h',h,ite_false,false_and,decide_false]
  exact ⟨rest,run⟩

abbrev Step := ControlFlow ((core.slice.iter.Iter Write) × alloc.vec.Vec Row) (core.result.Result (alloc.vec.Vec Row) RepairError)

/-- What follows the checks of the target and the width. -/
def placed (O : Bool) (limit : Std.Usize) (sections : Slice (Std.Usize × Std.Usize)) (w : Write) (width : Std.Usize)
    (iter' : core.slice.iter.Iter Write) (result : alloc.vec.Vec Row) : Result Step := do
  let r ← core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from w.output_offset
  let r1 ← core.result.Result.map_err P.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorRepairError r (RepairError.Offset.constructor)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o1 ← lift (Usize.checked_add val width)
    let o2 ← core.option.Option.filter (checked_writes.closure.Insts.CoreOpsFunctionFnOnceTupleShared3UsizeBool O) o1 limit
    let r2 ← core.option.Option.ok_or o2 (RepairError.Invalid (toStr "code repair out of bounds"))
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i ← core.slice.Slice.iter sections
      let (b2,_) ← core.slice.iter.IteratorSliceIter.any
        (checked_writes.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2PairUsizeUsizeBool O) i (val,val1)
      if b2 then
        let a ← lift (core.num.U64.to_le_bytes w.value)
        let result1 ← alloc.vec.Vec.push result ({ output := { start := val, «end» := val1 }, bytes := a } : ValidatedWrite)
        ok (cont (iter',result1))
      else ok (done (core.result.Result.Err (RepairError.Invalid (toStr "code repair exceeds executable sections"))))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (alloc.vec.Vec ValidatedWrite)
        (core.convert.FromSame RepairError) residual
      ok (done r3)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (alloc.vec.Vec ValidatedWrite)
      (core.convert.FromSame RepairError) residual
    ok (done r2)

theorem refused (e : RepairError) : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (alloc.vec.Vec Row)
    (core.convert.FromSame RepairError) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem around (width : Std.Usize) :
    (do
      let ri ← core.ops.range.RangeInclusive.new 1#usize 8#usize
      core.ops.range.RangeInclusive.contains core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize ri width) =
      ok (decide (1 ≤ width.val ∧ width.val ≤ 8)) := by
  have lower : (1#usize).val = 1 := rfl
  have upper : (8#usize).val = 8 := rfl
  by_cases h : 1 ≤ width.val <;>
    simp only [core.ops.range.RangeInclusive.new,core.ops.range.RangeInclusive.contains,core.cmp.PartialOrdUsize,core.cmp.impls.PartialOrdUsize.le,
      liftFun2,lift,lower,upper,h,true_and,false_and,decide_true,decide_false,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false,bind_ok,bind_tc_ok]

theorem placed_exact (O : Bool) (limit : Std.Usize) (sections : Slice (Std.Usize × Std.Usize)) (w : Write) (width : Std.Usize)
    (wide : width.val = w.width.val) (iter' : core.slice.iter.Iter Write) (result : alloc.vec.Vec Row) (room : result.val.length < Std.Usize.max) :
    (¬ (last w ≤ limit.val ∧ ∃ r ∈ sections.val, r.1.val ≤ w.output_offset.val ∧ last w ≤ r.2.val) ∧
      ∃ e, placed O limit sections w width iter' result = ok (done (.Err e))) ∨
    ((last w ≤ limit.val ∧ ∃ r ∈ sections.val, r.1.val ≤ w.output_offset.val ∧ last w ≤ r.2.val) ∧
      ∃ v result', Same w v ∧ result'.val = result.val ++ [v] ∧ placed O limit sections w width iter' result = ok (cont (iter',result'))) := by
  have top := limit.hBounds
  obtain ⟨r,convert,fits,big⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec w.output_offset)
  rw [placed,convert]
  by_cases small : w.output_offset.val ≤ Std.Usize.max
  · obtain ⟨start,rfl,at_⟩ := fits small
    simp only [bind_ok,bind_tc_ok,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,lift]
    by_cases inside : last w ≤ limit.val
    · have sum : start.val + width.val ≤ Std.Usize.max := by have := limit.hSize; simp only [last] at inside; scalar_tac
      obtain ⟨stop,add,isstop⟩ : ∃ z, Usize.checked_add start width = some z ∧ z.val = last w := by
        have := Usize.checked_add_bv_spec start width
        cases h : Usize.checked_add start width with
        | none => rw [h] at this; simp only at this; omega
        | some z => rw [h] at this; exact ⟨z,rfl,by simp only at this; rw [this.2.1,at_,wide]; rfl⟩
      have le : stop <= limit := show stop.val ≤ limit.val by rw [isstop]; exact inside
      obtain ⟨left,ask⟩ := owner sections O start stop
      simp only [add,core.option.Option.filter,checked_writes.closure.Insts.CoreOpsFunctionFnOnceTupleShared3UsizeBool.call_once,le,decide_true,
        bind_ok,bind_tc_ok,ite_true,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,core.slice.Slice.iter,ask,uncurry]
      by_cases own : ∃ r ∈ sections.val, r.1.val ≤ w.output_offset.val ∧ last w ≤ r.2.val
      · have yes : (sections.val.any fun r => decide (r.1.val ≤ start.val ∧ stop.val ≤ r.2.val)) = true := by
          rw [List.any_eq_true,at_,isstop]; simpa using own
        obtain ⟨result',push,isr⟩ := Straight.result (alloc.vec.Vec.push_spec result
          ({ output := { start := start, «end» := stop }, bytes := core.num.U64.to_le_bytes w.value } : ValidatedWrite) room)
        refine .inr ⟨⟨inside,own⟩,_,result',?_,isr,?_⟩
        · exact ⟨at_,isstop,rfl⟩
        · simp only [yes,ite_true,push,bind_ok,bind_tc_ok]
      · have no : (sections.val.any fun r => decide (r.1.val ≤ start.val ∧ stop.val ≤ r.2.val)) = false := by
          rw [Bool.eq_false_iff,ne_eq,List.any_eq_true,at_,isstop]; simpa using own
        refine .inl ⟨fun h => own h.2,?_⟩
        simp only [no,Bool.false_eq_true,ite_false]
        exact ⟨_,rfl⟩
    · refine .inl ⟨fun h => inside h.1,?_⟩
      have out : ∀ z, Usize.checked_add start width = some z → ¬ z <= limit := fun z h le => by
        have := Usize.checked_add_bv_spec start width
        rw [h] at this
        have le : z.val ≤ limit.val := le
        simp only at this
        simp only [last] at inside; omega
      cases h : Usize.checked_add start width with
      | none =>
        simp only [core.option.Option.filter,bind_ok,bind_tc_ok,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch]
        simp only [refused,bind_ok,bind_tc_ok]
        exact ⟨_,rfl⟩
      | some z =>
        simp only [core.option.Option.filter,checked_writes.closure.Insts.CoreOpsFunctionFnOnceTupleShared3UsizeBool.call_once,out z h,decide_false,
          bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch]
        simp only [refused,bind_ok,bind_tc_ok]
        exact ⟨_,rfl⟩
  · obtain rfl := big (by omega)
    refine .inl ⟨fun h => ?_,?_⟩
    · have := h.1; simp only [last] at this; scalar_tac
    · simp only [bind_ok,bind_tc_ok,core.result.Result.map_err,P.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorRepairError.call_once,
        RepairError.Offset.constructor,core.result.Result.Insts.CoreOpsTry.branch]
      simp only [refused,bind_ok,bind_tc_ok]
      exact ⟨_,rfl⟩

theorem admitted (O : Bool) (limit : Std.Usize) (strings : Bool) (sections : Slice (Std.Usize × Std.Usize))
    (iter iter' : core.slice.iter.Iter Write) (w : Write) (next : core.slice.iter.IteratorSliceIter.next iter = ok (some w,iter'))
    (result : alloc.vec.Vec Row) (room : result.val.length < Std.Usize.max) :
    (¬ Valid limit.val strings sections.val w ∧ ∃ e, checked_writes_loop.body O limit strings sections iter result = ok (done (.Err e))) ∨
    (Valid limit.val strings sections.val w ∧ ∃ v result', Same w v ∧ result'.val = result.val ++ [v] ∧
      checked_writes_loop.body O limit strings sections iter result = ok (cont (iter',result'))) := by
  have wide : (core.convert.num.FromUsizeU8.from w.width).val = w.width.val := by simp
  have kind : (w.target = .SymbolName ↔ strings = true) ↔ named w.target = strings := by
    rw [← named_iff]; cases strings <;> cases named w.target <;> simp
  rw [checked_writes_loop.body]
  simp only [show core.slice.iter.IteratorSliceIter.next iter = _ from next,uncurry,lift,bind_ok,bind_tc_ok,target,bne_iff_ne,ne_eq]
  generalize core.convert.num.FromUsizeU8.from w.width = width at wide
  by_cases t : named w.target = strings
  · simp only [t,not_true,ite_false]
    have near := around width
    rw [wide] at near
    have shift {T : Type} (k : Bool → Result T) : (do
        let ri ← core.ops.range.RangeInclusive.new 1#usize 8#usize
        let b ← core.ops.range.RangeInclusive.contains core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize ri width
        k b) = k (decide (1 ≤ w.width.val ∧ w.width.val ≤ 8)) := by
      refine (bind_assoc_eq _ _ _).symm.trans ?_
      exact Straight.pass near _
    simp only [shift]
    by_cases r : 1 ≤ w.width.val ∧ w.width.val ≤ 8
    · simp only [r,and_self,decide_true,ite_true]
      have rest := placed_exact O limit sections w width wide iter' result room
      simp only [placed,lift,bind_ok,bind_tc_ok] at rest
      cases strings with
      | false =>
        simp only [Bool.false_eq_true,ite_false]
        rcases rest with ⟨bad,e,run⟩ | ⟨good,v,result',same,isr,run⟩
        · exact .inl ⟨fun h => bad h.2.2.2.2,e,run⟩
        · exact .inr ⟨⟨kind.mpr t,r.1,r.2,by simp,good⟩,v,result',same,isr,run⟩
      | true =>
        by_cases one : width = 1#usize
        · have one' : w.width.val = 1 := by rw [← wide,one]; rfl
          simp only [ite_true,one,not_true,ite_false]
          rw [one] at rest
          rcases rest with ⟨bad,e,run⟩ | ⟨good,v,result',same,isr,run⟩
          · exact .inl ⟨fun h => bad h.2.2.2.2,e,run⟩
          · exact .inr ⟨⟨kind.mpr t,r.1,r.2,fun _ => one',good⟩,v,result',same,isr,run⟩
        · refine .inl ⟨fun h => one (UScalar.eq_of_val_eq (wide.trans (h.2.2.2.1 rfl))),?_⟩
          simp only [ite_true,one,not_false_iff]
          exact ⟨_,rfl⟩
    · refine .inl ⟨fun h => r ⟨h.2.1,h.2.2.1⟩,?_⟩
      simp only [r,decide_false,Bool.false_eq_true,ite_false]
      exact ⟨_,rfl⟩
  · refine .inl ⟨fun h => t (kind.mp h.1),?_⟩
    simp only [t,not_false_iff,ite_true]
    exact ⟨_,rfl⟩

abbrev inst (O : Bool) := checked_writes.closure_3.Insts.CoreOpsFunctionFnMutPairMut2ValidatedWriteMut3ValidatedWriteBool O

theorem back (x : Std.U64) : core.num.U64.from_le_bytes (core.num.U64.to_le_bytes x) = x :=
  UScalar.eq_of_val_eq ((Stub.word64 _).trans (LeFields.value64 x))

/-- Equal neighbours go, and nothing else changes. -/
theorem thinned (O : Bool) (o : Row) (rs : List Row) (made : ∀ v ∈ o :: rs, ∃ x, v.bytes = core.num.U64.to_le_bytes x) :
    ∃ t, alloc.vec.Vec.dedup_by.scan (inst O) () o rs = ok (o :: t) ∧ (∀ v, v ∈ o :: t ↔ v ∈ o :: rs) ∧
      (o :: t).Sublist (o :: rs) ∧ (o :: t).IsChain (· ≠ ·) := by
  induction rs generalizing o with
  | nil => exact ⟨[],rfl,fun _ => Iff.rfl,.refl _,.singleton _⟩
  | cons r rs ih =>
    have call : ∃ b, (inst O).call_mut () (r,o) = ok ((b,r,o),()) ∧ (b = true ↔ r = o) := by
      obtain ⟨x,hx⟩ := made r (by simp)
      obtain ⟨y,hy⟩ := made o (by simp)
      obtain ⟨⟨a,b⟩,c⟩ := r
      obtain ⟨⟨a',b'⟩,c'⟩ := o
      simp only at hx hy
      subst hx hy
      by_cases h1 : a = a' <;> by_cases h2 : b = b' <;>
        simp only [core.ops.function.FnMut.stateFirst,checked_writes.closure_3.Insts.CoreOpsFunctionFnMutPairMut2ValidatedWriteMut3ValidatedWriteBool.call_mut,
          uncurry,h1,h2,ite_true,ite_false,lift,back,bind_ok,bind_tc_ok]
      · refine ⟨_,rfl,?_⟩
        rw [decide_eq_true_eq]
        constructor
        · rintro rfl; rfl
        · intro h
          have := congrArg (fun r : Row => core.num.U64.from_le_bytes r.bytes) h
          simpa only [back] using this
      all_goals exact ⟨_,rfl,by simp [h1,h2]⟩
    obtain ⟨b,call,is⟩ := call
    rw [alloc.vec.Vec.dedup_by.scan]
    refine (exists_congr fun t => and_congr_left' (Eq.congr_left (Straight.pass call _))).mpr ?_
    simp only
    cases b with
    | true =>
      obtain rfl := is.mp rfl
      obtain ⟨t,run,mem,sub,chain⟩ := ih r fun v m => made v (List.mem_cons_of_mem _ m)
      exact ⟨t,run,fun v => (mem v).trans (by simp),sub.trans (List.sublist_cons_self _ _),chain⟩
    | false =>
      have ne : r ≠ o := fun h => by simpa using is.mpr h
      obtain ⟨t,run,mem,sub,chain⟩ := ih r fun v m => made v (List.mem_cons_of_mem _ m)
      exact ⟨r :: t,by simp only [Bool.false_eq_true,ite_false,run,bind_ok,bind_tc_ok],fun v => by rw [List.mem_cons,mem,List.mem_cons (l := r :: rs)],
        sub.cons_cons _,.cons_cons (Ne.symm ne) chain⟩

/-- Some row starts before the one in front of it ends. -/
def clash : List Row → Bool
  | a :: b :: rest => decide (b.output.start.val < a.output.end.val) || clash (b :: rest)
  | _ => false

def pairs : List Row → List (List Row)
  | a :: b :: rest => [a,b] :: pairs (b :: rest)
  | _ => []

theorem windows_yield (l : List Row) (s : Slice Row) (is : s.val = l) (pos : 0 < (2#usize).val) :
    ∃ ws, (IteratorWindows Row).Yields ⟨s,2#usize,pos⟩ ws ∧ ws.map (·.val) = pairs l := by
  have two : (2#usize).val = 2 := rfl
  induction l generalizing s with
  | nil => exact ⟨[],.nil (by simp only [core.slice.iter.IteratorWindows.next,is]; rfl),rfl⟩
  | cons a l ih =>
    cases l with
    | nil => exact ⟨[],.nil (by simp only [core.slice.iter.IteratorWindows.next,is]; rfl),rfl⟩
    | cons b l =>
      obtain ⟨ws,yields,maps⟩ := ih (.from (s.val.drop 1) (by rw [List.length_drop]; exact (Nat.sub_le _ _).trans s.property)) (by simp [is])
      refine ⟨_ :: ws,.cons (by
        change core.slice.iter.IteratorWindows.next _ = _
        unfold core.slice.iter.IteratorWindows.next
        exact ite_eq_left (by simp only [is,two,List.length_cons]; omega)) yields,?_⟩
      simp [maps,pairs,is,two]

theorem overlapping (O : Bool) (s : Slice Row) (pos : 0 < (2#usize).val) :
    ∃ rest, Iterator.any.default (IteratorWindows Row) (checked_writes.closure_4.Insts.CoreOpsFunctionFnMutTupleShared2SliceValidatedWriteBool O)
      ⟨s,2#usize,pos⟩ () = ok (clash s.val,rest) := by
  obtain ⟨ws,yields,maps⟩ := windows_yield s.val s rfl pos
  let key (w : List Row) : Bool := match w with
    | [a,b] => decide (b.output.start.val < a.output.end.val)
    | _ => false
  have two : ∀ (l : List Row), ∀ w ∈ pairs l, ∃ a b, w = [a,b] := by
    intro l
    induction l with
    | nil => simp [pairs]
    | cons a l ih =>
      cases l with
      | nil => simp [pairs]
      | cons b l =>
        intro w m
        rcases List.mem_cons.mp m with rfl | m
        · exact ⟨a,b,rfl⟩
        · exact ih w m
  obtain ⟨rest,run,_⟩ := yields.any (checked_writes.closure_4.Insts.CoreOpsFunctionFnMutTupleShared2SliceValidatedWriteBool O) () (fun w => key w.val)
    fun w m => by
      obtain ⟨a,b,is⟩ := two s.val w.val (maps ▸ List.mem_map_of_mem m)
      have zero : Slice.index_usize w 0#usize = ok a := by simp [Slice.index_usize,is]
      have one : Slice.index_usize w 1#usize = ok b := by simp [Slice.index_usize,is]
      simp only [checked_writes.closure_4.Insts.CoreOpsFunctionFnMutTupleShared2SliceValidatedWriteBool.call_mut,zero,one,ValidatedRange.impl.end,
        bind_ok,bind_tc_ok,key,is]
      rfl
  refine ⟨rest,run.trans ?_⟩
  congr 2
  have : ∀ (l : List Row), (pairs l).any key = clash l := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      cases l with
      | nil => rfl
      | cons b l => rw [pairs,clash,List.any_cons,ih]
  rw [← this,← maps,List.any_map]
  rfl

/-- Without a clash each row ends before all later ones start. -/
theorem apart (l : List Row) (full : ∀ v ∈ l, v.output.start.val ≤ v.output.end.val) (h : clash l = false) :
    l.Pairwise fun a b => a.output.end.val ≤ b.output.start.val := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      simp only [clash,Bool.or_eq_false_iff,decide_eq_false_iff_not,Nat.not_lt] at h
      have rest := ih (fun v m => full v (List.mem_cons_of_mem _ m)) h.2
      refine List.pairwise_cons.mpr ⟨fun v m => ?_,rest⟩
      rcases List.mem_cons.mp m with rfl | m
      · exact h.1
      · have := (List.pairwise_cons.mp rest).1 v m
        have := full b (by simp); omega

theorem clash_pair (l : List Row) (chain : l.IsChain (· ≠ ·)) (order : l.Pairwise fun a b => a.output.start.val ≤ b.output.start.val)
    (h : clash l = true) : ∃ a ∈ l, ∃ b ∈ l, a ≠ b ∧ a.output.start.val ≤ b.output.start.val ∧ b.output.start.val < a.output.end.val := by
  induction l with
  | nil => simp [clash] at h
  | cons a l ih =>
    cases l with
    | nil => simp [clash] at h
    | cons b l =>
      simp only [clash,Bool.or_eq_true,decide_eq_true_eq] at h
      rcases h with h | h
      · exact ⟨a,by simp,b,by simp,(List.isChain_cons_cons.mp chain).1,(List.pairwise_cons.mp order).1 b (by simp),h⟩
      · obtain ⟨c,mc,d,md,rest⟩ := ih (List.isChain_cons_cons.mp chain).2 (List.pairwise_cons.mp order).2 h
        exact ⟨c,List.mem_cons_of_mem _ mc,d,List.mem_cons_of_mem _ md,rest⟩

theorem starts (O : Bool) : core.slice.Slice.KeyOrder (checked_writes.closure_2.Insts.CoreOpsFunctionFnMutTupleShared2ValidatedWriteUsize O)
    core.cmp.OrdUsize () (fun a b : Row => decide (a.output.start.val < b.output.start.val)) := by
  refine ⟨⟨fun r => r.output.start,fun _ => rfl,fun a b => ?_⟩,?_,?_⟩
  · simp [core.cmp.impls.PartialOrdUsize.lt]
  · intro a b h; simp at *; omega
  · intro a b c h g; simp at *; omega

/-- Two repairs which give one byte to two owners. -/
def Conflict (writes : List Write) : Prop :=
  ∃ w ∈ writes, ∃ v ∈ writes, (w.output_offset,w.width,w.value) ≠ (v.output_offset,v.width,v.value) ∧
    w.output_offset.val < last v ∧ v.output_offset.val < last w

/-- The end of the loop: sort, drop repeated rows and look for overlaps. -/
theorem finished (O : Bool) (limit : Std.Usize) (strings : Bool) (sections : Slice (Std.Usize × Std.Usize))
    (iter t : core.slice.iter.Iter Write) (next : core.slice.iter.IteratorSliceIter.next iter = ok (none,t)) (result : alloc.vec.Vec Row)
    (writes : List Write) (full : ∀ w ∈ writes, 1 ≤ w.width.val)
    (from_ : ∀ v ∈ result.val, ∃ w ∈ writes, Same w v) (into : ∀ w ∈ writes, ∃ v ∈ result.val, Same w v) :
    ((O = false ∧ Conflict writes) ∧ ∃ e, checked_writes_loop.body O limit strings sections iter result = ok (done (.Err e))) ∨
    ((O = false → ¬ Conflict writes) ∧ ∃ out, checked_writes_loop.body O limit strings sections iter result = ok (done (.Ok out)) ∧
      (∀ v ∈ out.val, ∃ w ∈ writes, Same w v) ∧ (∀ w ∈ writes, ∃ v ∈ out.val, Same w v) ∧
      (out.val.Pairwise fun a b => a.output.start.val ≤ b.output.start.val) ∧
      (O = false → out.val.Pairwise fun a b => a.output.end.val ≤ b.output.start.val)) := by
  obtain ⟨s,sort,perm,order⟩ := Straight.result (core.slice.Slice.sort_unstable_by_key.spec _ _ (alloc.vec.Vec.deref_mut result).1 () _ (starts O))
  have perm : s.val.Perm result.val := perm
  have order : s.val.Pairwise fun a b => a.output.start.val ≤ b.output.start.val := order.imp fun h => by simpa using h
  have kept : ∃ out, alloc.vec.Vec.dedup_by (inst O) ((alloc.vec.Vec.deref_mut result).2 s) () = ok out ∧ (∀ v, v ∈ out.val ↔ v ∈ s.val) ∧
      out.val.Sublist s.val ∧ out.val.IsChain (· ≠ ·) := by
    have is : ((alloc.vec.Vec.deref_mut result).2 s).val = s.val := rfl
    cases l : s.val with
    | nil =>
      refine ⟨(alloc.vec.Vec.deref_mut result).2 s,?_,fun v => by rw [is,l],by rw [is,l],by rw [is,l]; exact .nil⟩
      unfold alloc.vec.Vec.dedup_by
      split
      · rfl
      · rename_i h; rw [is,l] at h; cases h
    | cons o rs =>
      obtain ⟨u,run,mem,sub,chain⟩ := thinned O o rs fun v m => by
        obtain ⟨w,_,h⟩ := from_ v (perm.mem_iff.mp (l ▸ m)); exact ⟨w.value,h.2.2⟩
      obtain ⟨out,go,iso⟩ := Straight.result (alloc.vec.Vec.dedup_by_eq (inst O) ((alloc.vec.Vec.deref_mut result).2 s) () o rs _ (is.trans l) run)
      exact ⟨out,go,by rw [iso]; exact mem,by rw [iso]; exact sub,by rw [iso]; exact chain⟩
  obtain ⟨out,drop,mem,sub,chain⟩ := kept
  have order := order.sublist sub
  have mem (v) : v ∈ out.val ↔ v ∈ result.val := (mem v).trans perm.mem_iff
  have from_ : ∀ v ∈ out.val, ∃ w ∈ writes, Same w v := fun v m => from_ v ((mem v).mp m)
  have into : ∀ w ∈ writes, ∃ v ∈ out.val, Same w v := fun w m => by
    obtain ⟨v,m,h⟩ := into w m; exact ⟨v,(mem v).mpr m,h⟩
  have ds : (alloc.vec.Vec.deref out).val = out.val := by simp [alloc.vec.Vec.deref,alloc.vec.Vec.val]
  have pos : 0 < (2#usize).val := by decide
  obtain ⟨rest,ask⟩ := overlapping O (alloc.vec.Vec.deref out) pos
  rw [ds] at ask
  have cut : core.slice.Slice.windows (alloc.vec.Vec.deref out) 2#usize = ok ⟨alloc.vec.Vec.deref out,2#usize,pos⟩ := rfl
  have body : checked_writes_loop.body O limit strings sections iter result =
      if O = true then ok (done (.Ok out)) else if clash out.val = true then ok (done (.Err (.Invalid (toStr "code repairs overlap")))) else ok (done (.Ok out)) := by
    rw [checked_writes_loop.body]
    simp only [show core.slice.iter.IteratorSliceIter.next iter = _ from next,uncurry,lift,bind_ok,bind_tc_ok,sort,drop,cut,ask]
  cases O with
  | true => exact .inr ⟨by simp,out,by rw [body]; rfl,from_,into,order,by simp⟩
  | false =>
    cases c : clash out.val with
    | true =>
      refine .inl ⟨⟨rfl,?_⟩,_,by rw [body,c]; rfl⟩
      obtain ⟨a,ma,b,mb,ne,le,lt⟩ := clash_pair _ chain order c
      obtain ⟨w,mw,hw⟩ := from_ a ma
      obtain ⟨v,mv,hv⟩ := from_ b mb
      have := full v mv
      refine ⟨w,mw,v,mv,fun h => ne ?_,?_,?_⟩
      · simp only [Prod.mk.injEq] at h
        obtain ⟨h1,h2,h3⟩ := h
        obtain ⟨⟨p,q⟩,r⟩ := a
        obtain ⟨⟨p',q'⟩,r'⟩ := b
        have e1 : p = p' := UScalar.eq_of_val_eq (by have := hw.1; have := hv.1; simp only [h1] at *; omega)
        have e2 : q = q' := UScalar.eq_of_val_eq (by have := hw.2.1; have := hv.2.1; simp only [last,h1,h2] at *; omega)
        have e3 : r = r' := by have x := hw.2.2; have y := hv.2.2; simp only [h3] at x y; rw [x,y]
        rw [e1,e2,e3]
      · have := hw.1; have := hv.1; simp only [last]; omega
      · have := hw.2.1; have := hv.1; omega
    | false =>
      have far := apart out.val (fun v m => by
        obtain ⟨w,_,h⟩ := from_ v m; have := h.1; have := h.2.1; simp only [last] at this; omega) c
      refine .inr ⟨fun _ => ?_,out,by rw [body,c]; rfl,from_,into,order,fun _ => far⟩
      rintro ⟨w,mw,v,mv,ne,lt,gt⟩
      obtain ⟨a,ma,ha⟩ := into w mw
      obtain ⟨b,mb,hb⟩ := into v mv
      have := ha.1; have := ha.2.1; have := hb.1; have := hb.2.1
      by_cases same : a = b
      · subst same
        apply ne
        have e1 : w.output_offset = v.output_offset := UScalar.eq_of_val_eq (by omega)
        have e2 : w.width = v.width := UScalar.eq_of_val_eq (by simp only [last,e1] at *; omega)
        have e3 : w.value = v.value := by
          have := congrArg core.num.U64.from_le_bytes (ha.2.2.symm.trans hb.2.2)
          simpa only [back] using this
        rw [e1,e2,e3]
      · have : a.output.end.val ≤ b.output.start.val ∨ b.output.end.val ≤ a.output.start.val := by
          obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem ma
          obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem mb
          have far := List.pairwise_iff_getElem.mp far
          rcases Nat.lt_trichotomy i j with h | rfl | h
          · exact .inl (far i j hi hj h)
          · exact absurd rfl same
          · exact .inr (far j i hj hi h)
        omega

/-- For any repairs in any order, `checked_writes` refuses exactly an invalid one or, unless overlaps are allowed, two different ones
which share a byte. Otherwise the rows are the repairs, sorted by offset and without overlaps. -/
theorem checked_exact (O : Bool) (limit : Std.Usize) (writes : Slice Write) (strings : Bool) (sections : Slice (Std.Usize × Std.Usize)) :
    (((∃ w ∈ writes.val, ¬ Valid limit.val strings sections.val w) ∨ O = false ∧ Conflict writes.val) ∧
      ∃ e, checked_writes O limit writes strings sections = ok (.Err e)) ∨
    ((∀ w ∈ writes.val, Valid limit.val strings sections.val w) ∧ (O = false → ¬ Conflict writes.val) ∧
      ∃ out, checked_writes O limit writes strings sections = ok (.Ok out) ∧
        (∀ v ∈ out.val, ∃ w ∈ writes.val, Same w v) ∧ (∀ w ∈ writes.val, ∃ v ∈ out.val, Same w v) ∧
        (out.val.Pairwise fun a b => a.output.start.val ≤ b.output.start.val) ∧
        (O = false → out.val.Pairwise fun a b => a.output.end.val ≤ b.output.start.val)) := by
  have cap : writes.val.length ≤ Std.Usize.max := writes.property
  suffices walk : ∀ (left before : List Write) (iter : core.slice.iter.Iter Write) (result : alloc.vec.Vec Row),
      writes.val = before ++ left → (IteratorSliceIter Write).Yields iter left → result.val.length = before.length →
      (∀ w ∈ before, Valid limit.val strings sections.val w) →
      (∀ v ∈ result.val, ∃ w ∈ before, Same w v) → (∀ w ∈ before, ∃ v ∈ result.val, Same w v) →
      (((∃ w ∈ writes.val, ¬ Valid limit.val strings sections.val w) ∨ O = false ∧ Conflict writes.val) ∧
        ∃ e, checked_writes_loop O iter limit strings sections result = ok (.Err e)) ∨
      ((∀ w ∈ writes.val, Valid limit.val strings sections.val w) ∧ (O = false → ¬ Conflict writes.val) ∧
        ∃ out, checked_writes_loop O iter limit strings sections result = ok (.Ok out) ∧
          (∀ v ∈ out.val, ∃ w ∈ writes.val, Same w v) ∧ (∀ w ∈ writes.val, ∃ v ∈ out.val, Same w v) ∧
          (out.val.Pairwise fun a b => a.output.start.val ≤ b.output.start.val) ∧
          (O = false → out.val.Pairwise fun a b => a.output.end.val ≤ b.output.start.val)) by
    have rows := Iterator.Yields.ofSlice writes 0
    rw [List.drop_zero] at rows
    have := walk writes.val [] ⟨writes,0⟩ (alloc.vec.Vec.with_capacity ValidatedWrite (Slice.len writes)) rfl rows rfl (by simp)
      (fun v m => by simp [alloc.vec.Vec.with_capacity] at m) (by simp)
    have start : checked_writes O limit writes strings sections = checked_writes_loop O ⟨writes,0⟩ limit strings sections
        (alloc.vec.Vec.with_capacity ValidatedWrite (Slice.len writes)) := by
      rw [checked_writes]
      exact Straight.pass (show SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter writes = ok ⟨writes,0⟩ from rfl) _
    rw [start]
    exact this
  intro left
  induction left with
  | nil =>
    intro before iter result split yields len valid from_ into
    rw [List.append_nil] at split
    rw [split]
    cases yields with
    | nil stop =>
      have open_ (r) (h : checked_writes_loop.body O limit strings sections iter result = ok (done r)) :
          checked_writes_loop O iter limit strings sections result = ok r := by
        rw [checked_writes_loop,loop.eq_1]; simp only [h,bind_ok,bind_tc_ok]
      rcases finished O limit strings sections iter _ stop result before (fun w m => (valid w m).2.1) from_ into with
        ⟨bad,e,run⟩ | ⟨good,out,run,rest⟩
      · exact .inl ⟨.inr bad,e,open_ _ run⟩
      · exact .inr ⟨valid,good,out,open_ _ run,rest⟩
  | cons w left ih =>
    intro before iter result split yields len valid from_ into
    cases yields with
    | @cons _ iter' _ _ next yields =>
      have room : result.val.length < Std.Usize.max := by
        have := congrArg List.length split; simp only [List.length_append,List.length_cons] at this; omega
      rcases admitted O limit strings sections iter iter' w next result room with ⟨bad,e,run⟩ | ⟨good,v,result',same,isr,run⟩
      · refine .inl ⟨.inl ⟨w,by rw [split]; simp,bad⟩,e,?_⟩
        rw [checked_writes_loop,loop.eq_1]; simp only [run,bind_ok,bind_tc_ok]
      · have onward : checked_writes_loop O iter limit strings sections result = checked_writes_loop O iter' limit strings sections result' := by
          rw [checked_writes_loop,loop.eq_1]; simp only [run,bind_ok,bind_tc_ok]; rfl
        rw [onward]
        refine ih (before ++ [w]) iter' result' (by rw [split]; simp) yields (by rw [isr]; simp [len]) ?_ ?_ ?_
        · intro x m
          rcases List.mem_append.mp m with m | m
          · exact valid x m
          · rw [List.mem_singleton.mp m]; exact good
        · intro x m
          rw [isr] at m
          rcases List.mem_append.mp m with m | m
          · obtain ⟨y,my,h⟩ := from_ x m; exact ⟨y,by simp [my],h⟩
          · rw [List.mem_singleton.mp m]; exact ⟨w,by simp,same⟩
        · intro x m
          rw [isr]
          rcases List.mem_append.mp m with m | m
          · obtain ⟨y,my,h⟩ := into x m; exact ⟨y,by simp [my],h⟩
          · rw [List.mem_singleton.mp m]; exact ⟨v,by simp,same⟩

#print axioms checked_exact

end RepairRows
