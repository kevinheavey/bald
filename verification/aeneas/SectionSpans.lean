import JobCounts

/-! Output sections that receive jobs get consecutive spans in file order. -/
open Aeneas Aeneas.Std Result
namespace bald_output_build
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Span := bald_output_apply_types.JobSpan

/-- Consecutive spans from `at_`: section, first slot and length. -/
def layout (g : Nat → Nat) : List Nat → Nat → List (Nat × Nat × Nat)
  | [], _ => []
  | s :: order, at_ => (s,at_,g s) :: layout g order (at_ + g s)

/-- Where section `s` starts. -/
def before (g : Nat → Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | t :: order, s => if t = s then 0 else g t + before g order s

def Span.key (s : Span) : Nat × Nat × Nat := (s.output_section.val,s.start.val,s.len.val)

theorem lay_loop (totals : Table) (n : Nat) (g : Nat → Nat) (ht : Holds totals n g) (order : Slice Std.U32) (rest : List Std.U32) :
    ∀ (k : Nat) (base : Table) (spans : alloc.vec.Vec Span) (cursor : Std.U32) (f : Nat → Nat), order.val.drop k = rest →
      Holds base n f → (∀ s ∈ rest, s.val < n) → (rest.map (·.val)).Nodup →
      cursor.val + (rest.map (g ·.val)).sum ≤ Std.U32.max → spans.val.length + rest.length ≤ Std.Usize.max →
      ∃ base' spans' cursor', lay_out_loop ⟨order,k⟩ totals base spans cursor = ok (base',spans',cursor') ∧
        Holds base' n (fun s => if s ∈ rest.map (·.val) then cursor.val + before g (rest.map (·.val)) s else f s) ∧
        spans'.val.map Span.key = spans.val.map Span.key ++ layout g (rest.map (·.val)) cursor.val ∧
        cursor'.val = cursor.val + (rest.map (g ·.val)).sum := by
  induction rest with
  | nil =>
    intro k base spans cursor f left hb _ _ _ _
    have past : ¬ k < order.val.length := by have := congrArg List.length left; simp at this; omega
    have step : lay_out_loop.body totals ⟨order,k⟩ base spans cursor = ok (.done (base,spans,cursor)) := by
      unfold lay_out_loop.body
      refine (Straight.pass (x := (none,⟨order,k⟩)) ?_ _).trans rfl
      simp [core.slice.iter.IteratorSliceIter.next,past]
    refine ⟨base,spans,cursor,?_,hb.congr fun _ _ => by simp,by simp [layout],by simp⟩
    unfold lay_out_loop; rw [loop.eq_def]; simp only [step,bind_ok]
  | cons s rest ih =>
    intro k base spans cursor f left hb inside nodup room space
    have lt : k < order.val.length := by have := congrArg List.length left; simp at this; omega
    have both : order.val[k] = s ∧ order.val.drop (k + 1) = rest := by
      rw [List.drop_eq_getElem_cons lt] at left; exact List.cons.inj left
    have next : core.slice.iter.IteratorSliceIter.next (⟨order,k⟩ : core.slice.iter.Iter Std.U32) = ok (some s,⟨order,k + 1⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next,lt]
      exact both.1
    have one := List.forall_mem_cons.mp inside
    have fresh := List.nodup_cons.mp nodup
    simp only [List.map_cons,List.sum_cons] at room
    simp only [List.length_cons] at space
    obtain ⟨i,ir,iv⟩ : ∃ i, bald_layout_merge_types.OutputSectionId.index s = ok i ∧ i.val = s.val := ⟨_,rfl,by simp⟩
    obtain ⟨x,xr,xv⟩ := ht.read i (iv ▸ one.1)
    obtain ⟨u,ur,_,hu⟩ := hb.write i (iv ▸ one.1) cursor
    obtain ⟨spans₁,pushed,val⟩ := Straight.result (alloc.vec.Vec.push_spec spans (⟨s,cursor,x⟩ : Span) (by change spans.val.length < _; omega))
    obtain ⟨c,cr,cw,cv⟩ := Straight.plus32 cursor x (by rw [xv,iv]; omega)
    rw [xv,iv] at cv
    have step : lay_out_loop.body totals ⟨order,k⟩ base spans cursor = ok (.cont (⟨order,k + 1⟩,u,spans₁,c)) := by
      unfold lay_out_loop.body
      refine (Straight.pass next _).trans ((Straight.pass ir _).trans ((Straight.pass xr _).trans ((Straight.pass ur _).trans ?_)))
      refine (Straight.pass rfl _).trans ((Straight.pass pushed _).trans ?_)
      exact Straight.pass (x := c) (by first | exact cr | exact congrArg ok cw) _
    obtain ⟨base',spans',cursor',run,hb',keys,cv'⟩ := ih (k + 1) u spans₁ c _ both.2 hu one.2 fresh.2 (by rw [cv]; omega)
      (by have := congrArg List.length val; simp at this; omega)
    refine ⟨base',spans',cursor',?_,hb'.congr fun a _ => ?_,?_,by rw [cv',cv]; simp; omega⟩
    · unfold lay_out_loop at run ⊢; rw [loop.eq_def]; simp only [step,bind_ok]; exact run
    · simp only [List.map_cons,List.mem_cons,before]
      by_cases e : a = s.val
      · subst e
        have := fresh.1
        simp [this,iv]
      · by_cases m : a ∈ rest.map (·.val)
        · simp only [m,e,Ne.symm e,ite_true,ite_false,or_true,cv]; omega
        · simp [m,e,iv]
    · rw [keys,val]; simp [layout,Span.key,cv,xv,iv]

theorem laid_out (order : Slice Std.U32) (totals base : Table) (n : Nat) (g : Nat → Nat) (ht : Holds totals n g)
    (hb : Holds base n (fun _ => 0)) (inside : ∀ s ∈ order.val, s.val < n) (nodup : (order.val.map (·.val)).Nodup)
    (room : (order.val.map (g ·.val)).sum ≤ Std.U32.max) :
    ∃ spans total out, lay_out order totals base = ok ((spans,total),out) ∧
      Holds out n (fun s => if s ∈ order.val.map (·.val) then before g (order.val.map (·.val)) s else 0) ∧
      spans.val.map Span.key = layout g (order.val.map (·.val)) 0 ∧ total.val = (order.val.map (g ·.val)).sum := by
  obtain ⟨out,spans,total,run,h,keys,v⟩ := lay_loop totals n g ht order order.val 0 base (alloc.vec.Vec.new Span) 0#u32 _ rfl hb
    inside nodup (by simpa using room) (by have := order.property; change 0 + _ ≤ _; omega)
  refine ⟨spans,total,out,?_,h.congr fun _ _ => by simp,by simpa using keys,by simpa using v⟩
  exact (Straight.pass rfl _).trans (Straight.pass run _)

theorem order_ids (n : Std.Usize) (totals : Table) (g : Nat → Nat) (ht : Holds totals n.val g) (small : n.val ≤ 2 ^ 32)
    {T : Type} (inst : core.ops.function.Fn T Std.U32 Std.U64) :
    ∃ v : alloc.vec.Vec Std.U32, core.iter.traits.iterator.Iterator.collect.default
        (core.iter.traits.iterator.IteratorMap
          (core.iter.traits.iterator.IteratorFilter (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
            (section_spans.closure.Insts.CoreOpsFunctionFnMutTupleShared2UsizeBool inst))
          P.Insts.CoreOpsFunctionFnMutTupleUsizeOutputSectionId)
        (core.iter.traits.collect.FromIteratorVec Std.U32)
        ⟨⟨⟨0#usize,n⟩,totals⟩,bald_layout_merge_types.OutputSectionId.from_usize_unchecked⟩ = ok v ∧
      v.val.map (·.val) = (List.range n.val).filter (fun s => 0 < g s) := by
  obtain ⟨xs,walk,vals⟩ := core.iter.traits.iterator.Iterator.Yields.range 0#usize n
  have vals : xs.map (·.val) = List.range n.val := by rw [List.range_eq_range']; simpa using vals
  have inside : ∀ x ∈ xs, x.val < n.val := fun x m => by
    have : x.val ∈ xs.map (·.val) := List.mem_map_of_mem m
    rw [vals] at this; simpa using this
  have kept := walk.filter (section_spans.closure.Insts.CoreOpsFunctionFnMutTupleShared2UsizeBool inst) totals
    (fun x => decide (0 < g x.val)) (fun x m => by
      obtain ⟨v,run,is⟩ := ht.read x (inside x m)
      refine (Straight.pass run _).trans ?_
      simp only [UScalar.lt_equiv,gt_iff_lt,is]; rfl)
  have ids := kept.map P.Insts.CoreOpsFunctionFnMutTupleUsizeOutputSectionId
    (bald_layout_merge_types.OutputSectionId.from_usize_unchecked) (fun x => (UScalar.cast .U32 x : Std.U32)) (fun x m => by
      have small : x.val ≤ Std.U32.max := by
        have := inside x (List.mem_filter.mp m).1; scalar_tac
      refine (Straight.pass (x := (UScalar.cast .U32 x : Std.U32)) ?_ _).trans rfl
      have m := top32
      unfold bald_layout_merge_types.OutputSectionId.from_usize_unchecked
      first
      | exact Straight.pass rfl _
      | (refine (Straight.pass rfl _).trans ?_
         refine (Straight.pass (Straight.holds _ (by rw [UScalar.le_equiv,m]; exact small)) _).trans ?_
         exact Straight.pass rfl _))
  obtain ⟨v,run,is⟩ := ids.collect (by
    rw [List.length_map]
    refine Nat.le_trans (List.length_filter_le _ _) ?_
    have b : xs.length = n.val := by simpa using congrArg List.length vals
    have c : n.val ≤ Std.Usize.max := by scalar_tac
    omega)
  refine ⟨v,run,?_⟩
  rw [is,← vals,List.filter_map,List.map_map]
  apply List.map_congr_left
  intro x m
  have := inside x (List.mem_filter.mp m).1
  change (UScalar.cast .U32 x : Std.U32).val = x.val
  rw [UScalar.cast_val_eq]
  refine Nat.mod_eq_of_lt ?_
  change x.val < 4294967296
  omega

theorem sum_kept (g : Nat → Nat) (l : List Nat) : ((l.filter (fun s => 0 < g s)).map g).sum = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : 0 < g a <;> simp [h,ih]; omega

theorem sorts {T : Type} (inst : core.ops.function.Fn T Std.U32 Std.U64) (offset : T) (place : Std.U32 → Std.U64)
    (gives : ∀ s, inst.call offset s = ok (place s)) :
    core.slice.Slice.KeyOrder (section_spans.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2OutputSectionIdFileOffset inst)
      bald_address_domains.FileOffset.Insts.CoreCmpOrd offset (fun a b => decide ((place a).val < (place b).val)) := by
  refine ⟨⟨place,fun s => (Straight.pass (gives s) _).trans rfl,fun a b => ?_⟩,?_,?_⟩
  · simp only [core.cmp.PartialOrd.lt_body,bald_address_domains.FileOffset.Insts.CoreCmpOrd,
      bald_address_domains.FileOffset.Insts.CoreCmpPartialOrdFileOffset,
      bald_address_domains.FileOffset.Insts.CoreCmpPartialOrdFileOffset.partial_cmp,
      bald_address_domains.FileOffset.Insts.CoreCmpOrd.cmp,bind_ok,core.cmp.impls.OrdU64.cmp]
    refine (Straight.pass rfl _).trans (congrArg ok ?_)
    rw [Bool.eq_iff_iff]; simp [Nat.compare_eq_lt]
  · intro a b h; simp at *; omega
  · intro a b c h g; simp at *; omega

/-- The spans cover every slot in turn: one for each section with jobs, in the order of the sections' file offsets. -/
theorem spans_follow_file_offsets {T : Type} (inst : core.ops.function.Fn T Std.U32 Std.U64) (offset : T) (place : Std.U32 → Std.U64)
    (gives : ∀ s, inst.call offset s = ok (place s)) (totals : Table) (n : Nat) (g : Nat → Nat) (ht : Holds totals n g) (small : n ≤ 2 ^ 32)
    (room : ((List.range n).map g).sum ≤ Std.U32.max) :
    ∃ (order : List Std.U32) (spans : alloc.vec.Vec Span) (base : alloc.vec.Vec Std.U32) (total : Std.Usize),
      section_spans inst totals offset = ok (spans,base,total) ∧
      (order.map (·.val)).Perm ((List.range n).filter (fun s => 0 < g s)) ∧ order.Pairwise (fun a b => (place a).val ≤ (place b).val) ∧
      spans.val.map Span.key = layout g (order.map (·.val)) 0 ∧
      Holds base.slice n (fun s => if s ∈ order.map (·.val) then before g (order.map (·.val)) s else 0) ∧
      total.val = ((List.range n).map g).sum := by
  have len : (Slice.len totals).val = n := by simp; exact ht.size
  subst len
  obtain ⟨ids,found,vals⟩ := order_ids (Slice.len totals) totals g ht small inst
  obtain ⟨s,sorted,perm,order⟩ := Straight.result (core.slice.Slice.sort_unstable_by_key.spec _ _ ids.slice offset _ (sorts inst offset place gives))
  obtain ⟨z,zr,hz⟩ := zeros (Slice.len totals)
  have perm' : (s.val.map (·.val)).Perm ((List.range (Slice.len totals).val).filter (fun s => 0 < g s)) := by
    rw [← vals]; exact perm.map _
  have total_ : (s.val.map (g ·.val)).sum = ((List.range (Slice.len totals).val).map g).sum := by
    rw [← sum_kept,← (perm'.map g).sum_eq,List.map_map]; rfl
  obtain ⟨spans,total,out,run,hout,keys,tv⟩ := laid_out s totals z.slice (Slice.len totals).val g ht hz
    (fun x m => by
      have := perm'.mem_iff.mp (List.mem_map_of_mem m)
      simpa using (List.mem_filter.mp this).1)
    (perm'.nodup_iff.mpr (List.nodup_range.filter _)) (by rw [total_]; exact room)
  refine ⟨s.val,spans,⟨out⟩,UScalar.cast .Usize total,?_,perm',order.imp (fun h => by simpa using h),keys,hout,?_⟩
  · unfold section_spans
    refine (Straight.pass rfl _).trans ((Straight.pass rfl _).trans ((Straight.pass found _).trans ((Straight.pass rfl _).trans ?_)))
    refine (Straight.pass sorted _).trans ((Straight.pass zr _).trans ((Straight.pass rfl _).trans ?_))
    have same : alloc.vec.Vec.deref (⟨s⟩ : alloc.vec.Vec Std.U32) = s := by
      apply Slice.ext; simp [alloc.vec.Vec.deref]; rfl
    change (lay_out (alloc.vec.Vec.deref (⟨s⟩ : alloc.vec.Vec Std.U32)) totals z.slice >>= _) = _
    rw [same]
    refine (Straight.pass run _).trans ?_
    exact Straight.pass rfl _
  · rw [← total_,← tv]; simp

#print axioms spans_follow_file_offsets
end bald_output_build
