import RepairRows

/-! A field is read as it was before earlier code repairs, whichever of them touch it. -/
open Aeneas Aeneas.Std Result ControlFlow bald_output_patch_validate
open core.iter.traits.iterator
namespace FieldRestore

set_option linter.unusedSimpArgs false

abbrev Row := ValidatedWrite

def owns (x : Nat) (w : Row) : Bool := decide (w.output.start.val ≤ x ∧ x < w.output.end.val)

/-- The byte at `x`: that of the original which holds `x`, else `base`. -/
def byte (rows : List Row) (x : Nat) (base : Option Std.U8) : Option Std.U8 :=
  match rows.find? (owns x) with
  | some w => w.bytes.val[x - w.output.start.val]?
  | none => base

/-- What `code_writes` establishes for the originals. -/
def Proper (rows : List Row) : Prop :=
  (∀ w ∈ rows, w.output.start.val < w.output.end.val ∧ w.output.end.val ≤ w.output.start.val + 8) ∧
    rows.Pairwise fun a b => a.output.end.val ≤ b.output.start.val

theorem slice_at {T : Type} (l : List T) (i j k : Nat) : (l.slice i j)[k]? = if k < j - i then l[i + k]? else none := by
  simp only [List.slice,List.getElem?_take,List.getElem?_drop]

theorem set_at {T : Type} (l s : List T) (i k : Nat) (room : i + s.length ≤ l.length) :
    (l.setSlice! i s)[k]? = if i ≤ k ∧ k < i + s.length then s[k - i]? else l[k]? := by
  have fits : min s.length (l.length - i) = s.length := by omega
  simp only [List.setSlice!,fits,List.take_length]
  by_cases a : k < i
  · rw [ite_eq_right (by omega),List.append_assoc,List.getElem?_append_left (by simp; omega),List.getElem?_take_of_lt a]
  · by_cases b : k < i + s.length
    · rw [ite_eq_left (by omega),List.append_assoc,List.getElem?_append_right (by simp; omega),List.getElem?_append_left (by simp; omega)]
      congr 1; simp; omega
    · rw [ite_eq_right (by omega),List.getElem?_append_right (by simp; omega),List.getElem?_drop]
      congr 1; simp; omega

theorem bytes_of (w : Row) (h : w.output.start.val < w.output.end.val ∧ w.output.end.val ≤ w.output.start.val + 8) :
    ∃ s, ValidatedWrite.impl.bytes w = ok s ∧ s.val = w.bytes.val.take (w.output.end.val - w.output.start.val) := by
  have eight : w.bytes.val.length = 8 := w.bytes.property
  obtain ⟨n,sub,wsub,isn⟩ := Straight.minusSize w.output.end w.output.start (by omega)
  refine ⟨.from (w.bytes.val.slice 0 n.val) (by simp only [List.slice,List.length_take,List.length_drop]; scalar_tac),?_,?_⟩
  · have fits : n.val ≤ w.bytes.val.length := by omega
    simp only [ValidatedWrite.impl.bytes,ValidatedRange.len,sub,wsub,lift,bind_ok,bind_tc_ok]
    simp [core.array.Array.index,core.ops.index.IndexSlice,core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index,
      Array.to_slice]
    omega
  · simp [List.slice,isn]

abbrev Rows := core.iter.adapters.take_while.TakeWhile (core.slice.iter.Iter Row) original_field.closure_2

abbrev itself := core.iter.traits.iterator.IteratorTakeWhile (IteratorSliceIter Row)
  original_field.closure_2.Insts.CoreOpsFunctionFnMutTupleShared3Shared1ValidatedWriteBool

/-- One original replaces the bytes it holds. -/
theorem restore_one (start stop : Std.Usize) (order : start.val ≤ stop.val) (iter iter' : Rows) (w : Row)
    (next : itself.next iter = ok (some w,iter')) (r : Slice Std.U8) (len : r.val.length = stop.val - start.val)
    (good : w.output.start.val < w.output.end.val ∧ w.output.end.val ≤ w.output.start.val + 8)
    (low : start.val < w.output.end.val) (high : w.output.start.val < stop.val) :
    ∃ r', original_field_loop.body start stop iter r = ok (cont (iter',r')) ∧ r'.val.length = stop.val - start.val ∧
      ∀ i, i < stop.val - start.val → r'.val[i]? = if owns (start.val + i) w then w.bytes.val[start.val + i - w.output.start.val]? else r.val[i]? := by
  have eight : w.bytes.val.length = 8 := w.bytes.property
  obtain ⟨a,maxed,isa⟩ : ∃ a, core.cmp.impls.OrdUsize.max start w.output.start = a ∧ a.val = max start.val w.output.start.val :=
    ⟨_,rfl,by simp only [core.cmp.impls.OrdUsize.max]; split <;> rename_i h <;> scalar_tac⟩
  obtain ⟨b,mined,isb⟩ : ∃ b, core.cmp.impls.OrdUsize.min stop w.output.end = b ∧ b.val = min stop.val w.output.end.val :=
    ⟨_,rfl,by simp only [core.cmp.impls.OrdUsize.min]; split <;> rename_i h <;> scalar_tac⟩
  have g1 : start.val ≤ a.val := by omega
  have g2 : start.val ≤ b.val := by omega
  have g3 : w.output.start.val ≤ a.val := by omega
  have g4 : w.output.start.val ≤ b.val := by omega
  have g5 : a.val ≤ b.val := by omega
  have la : a.val = start.val ∨ a.val = w.output.start.val := by omega
  have lb : b.val = stop.val ∧ stop.val ≤ w.output.end.val ∨ b.val = w.output.end.val ∧ w.output.end.val ≤ stop.val := by omega
  clear isa isb
  obtain ⟨i1,s1,w1,is1⟩ := Straight.minusSize a start g1
  obtain ⟨i2,s2,w2,is2⟩ := Straight.minusSize b start g2
  obtain ⟨i3,s3,w3,is3⟩ := Straight.minusSize a w.output.start g3
  obtain ⟨i4,s4,w4,is4⟩ := Straight.minusSize b w.output.start g4
  replace is1 : i1.val + start.val = a.val := by rw [is1]; exact Nat.sub_add_cancel g1
  replace is2 : i2.val + start.val = b.val := by rw [is2]; exact Nat.sub_add_cancel g2
  replace is3 : i3.val + w.output.start.val = a.val := by rw [is3]; exact Nat.sub_add_cancel g3
  replace is4 : i4.val + w.output.start.val = b.val := by rw [is4]; exact Nat.sub_add_cancel g4
  have hr : r.val.length + start.val = stop.val := by omega
  obtain ⟨bs,held,isbs⟩ := bytes_of w good
  have lbs : bs.val.length = w.output.end.val - w.output.start.val := by rw [isbs,List.length_take]; omega
  obtain ⟨⟨s,back⟩,cut,_,sl,put⟩ := Straight.result
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨i1,i2⟩ r (by change i1.val ≤ i2.val; omega) (by change i2.val ≤ r.val.length; omega))
  obtain ⟨d,read,isd,ld⟩ := Straight.result
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨i3,i4⟩ bs (by change i3.val ≤ i4.val; omega) (by change i4.val ≤ bs.val.length; omega))
  have sl : s.val.length = i2.val - i1.val := sl
  have ld : d.val.length = i4.val - i3.val := ld
  have isd : d.val = bs.val.slice i3.val i4.val := isd
  obtain ⟨c,copy,same⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s d (by
    change s.val.length = d.val.length; omega))
  subst same
  have after : (back c).val = r.val.setSlice! i1.val c.val := by rw [put,Slice.setSlice!_val]
  refine ⟨back c,?_,by rw [after]; simpa using len,fun i hi => ?_⟩
  · rw [original_field_loop.body]
    refine (Straight.pass next _).trans ?_
    simp only [ValidatedRange.impl.end,lift,maxed,mined,s1,s2,s3,s4,w1,w2,w3,w4,held,bind_ok,bind_tc_ok,uncurry,
      Slice.index_mut_SliceIndexRangeUsizeSliceInst,Slice.index_SliceIndexRangeUsizeSliceInst,cut,read,copy]
  · have hc : c.val.length + i3.val = i4.val := by omega
    have hi : i + start.val < stop.val := by omega
    clear sl ld len
    rw [after,set_at _ _ _ _ (by omega)]
    by_cases own : w.output.start.val ≤ start.val + i ∧ start.val + i < w.output.end.val
    · have where_ : i3.val + (i - i1.val) = start.val + i - w.output.start.val := by omega
      rw [ite_eq_left (by omega),ite_eq_left (by simpa [owns] using own),isd,slice_at,ite_eq_left (by omega),isbs,
        List.getElem?_take_of_lt (by omega),where_]
    · rw [ite_eq_right (by omega),ite_eq_right (by simpa [owns] using own)]

theorem restore_all (start stop : Std.Usize) (order : start.val ≤ stop.val) (rows : List Row) (proper : Proper rows)
    (touch : ∀ w ∈ rows, start.val < w.output.end.val ∧ w.output.start.val < stop.val) (iter : Rows) (yields : itself.Yields iter rows)
    (r : Slice Std.U8) (len : r.val.length = stop.val - start.val) :
    ∃ r', original_field_loop iter start stop r = ok r' ∧ r'.val.length = stop.val - start.val ∧
      ∀ i, i < stop.val - start.val → r'.val[i]? = byte rows (start.val + i) r.val[i]? := by
  induction rows generalizing iter r with
  | nil =>
    cases yields with
    | nil end_ =>
      refine ⟨r,?_,len,fun i _ => rfl⟩
      rw [original_field_loop,loop.eq_1]
      have : original_field_loop.body start stop iter r = ok (done r) := by
        rw [original_field_loop.body]; exact Straight.pass end_ _
      simp only [this,bind_ok,bind_tc_ok]
  | cons w rows ih =>
    cases yields with
    | cons next yields =>
      obtain ⟨apart,rest⟩ := List.pairwise_cons.mp proper.2
      have t := touch w (by simp)
      obtain ⟨r1,step,l1,at1⟩ := restore_one start stop order iter _ w next r len (proper.1 w (by simp)) t.1 t.2
      obtain ⟨r2,run,l2,at2⟩ := ih ⟨fun v m => proper.1 v (List.mem_cons_of_mem _ m),rest⟩ (fun v m => touch v (List.mem_cons_of_mem _ m)) _ yields r1 l1
      refine ⟨r2,?_,l2,fun i hi => ?_⟩
      · rw [original_field_loop,loop.eq_1]
        simp only [step,bind_ok,bind_tc_ok]
        exact run
      · rw [at2 i hi,at1 i hi]
        simp only [byte,List.find?_cons]
        cases own : owns (start.val + i) w with
        | false => simp
        | true =>
          have none_ : rows.find? (owns (start.val + i)) = none := by
            rw [List.find?_eq_none]
            intro v m
            have := apart v m
            simp only [owns,decide_eq_true_eq] at own ⊢
            omega
          simp [none_]

/-- Only the originals from the first that ends after the field starts to the last that starts before it ends matter. -/
theorem byte_window (rows : List Row) (proper : Proper rows) (cut : Nat) (start stop x : Nat)
    (before : ∀ i (h : i < rows.length), decide (rows[i].output.end.val ≤ start) = decide (i < cut))
    (low : start ≤ x) (high : x < stop) (base : Option Std.U8) :
    byte ((rows.drop cut).takeWhile fun w => decide (w.output.start.val < stop)) x base = byte rows x base := by
  have tail : ∀ l : List Row, Proper l → (l.takeWhile fun w => decide (w.output.start.val < stop)).find? (owns x) = l.find? (owns x) := by
    intro l p
    induction l with
    | nil => rfl
    | cons w l ih =>
      obtain ⟨apart,rest⟩ := List.pairwise_cons.mp p.2
      by_cases h : w.output.start.val < stop
      · rw [List.takeWhile_cons,ite_eq_left (decide_eq_true h),List.find?_cons,List.find?_cons,ih ⟨fun v m => p.1 v (List.mem_cons_of_mem _ m),rest⟩]
      · rw [List.takeWhile_cons,ite_eq_right (by simpa using h),List.find?_nil,eq_comm,List.find?_eq_none]
        intro v m
        simp only [owns,decide_eq_true_eq]
        rcases List.mem_cons.mp m with rfl | m
        · omega
        · have := apart v m; have := p.1 w (by simp); omega
  have head : (rows.take cut).find? (owns x) = none := by
    rw [List.find?_eq_none]
    intro v m
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem m
    rw [List.length_take] at hi
    have := before i (by omega)
    rw [decide_eq_true (show i < cut by omega),decide_eq_true_eq] at this
    simp only [List.getElem_take,owns,decide_eq_true_eq]
    omega
  have whole : rows.find? (owns x) = (rows.drop cut).find? (owns x) := by
    conv_lhs => rw [← List.take_append_drop cut rows]
    rw [List.find?_append,head,Option.none_or]
  rw [byte,byte,whole,tail _ ⟨fun v m => proper.1 v (List.mem_of_mem_drop m),proper.2.sublist (List.drop_sublist _ _)⟩]

/-- Where a test which holds first on a run stops. -/
theorem boundary (p : Row → Bool) (rows : List Row) (down : rows.Pairwise fun a b => p b = true → p a = true) :
    ∃ cut ≤ rows.length, ∀ i (h : i < rows.length), p rows[i] = decide (i < cut) := by
  induction rows with
  | nil => exact ⟨0,le_rfl,by simp⟩
  | cons r rows ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp down
    cases c : p r with
    | true =>
      obtain ⟨cut,within,split⟩ := ih rest
      refine ⟨cut + 1,by simp; omega,fun i h => ?_⟩
      cases i with
      | zero => simp [c]
      | succ i => simp only [List.getElem_cons_succ,split i (by simpa using h),Nat.add_lt_add_iff_right]
    | false =>
      refine ⟨0,Nat.zero_le _,fun i h => ?_⟩
      cases i with
      | zero => simp [c]
      | succ i =>
        have h' : i < rows.length := by simpa using h
        cases d : p rows[i] with
        | true => have := first _ (List.getElem_mem h') d; simp [c] at this
        | false => simp [d]

/-- For any image, any disjoint originals in order and any field of at most eight bytes, the field is refused exactly when it lies
outside the image, and otherwise each byte is that of the original which holds it, or the image's. -/
theorem field_exact (image : Slice Std.U8) (range : core.ops.range.Range Std.Usize) (originals : Slice Row) (proper : Proper originals.val)
    (narrow : range.end.val ≤ range.start.val + 8) (scratch : Std.Array Std.U8 8#usize) :
    ∃ answer scratch', original_field image range originals scratch = ok (answer,scratch') ∧
      (answer = none ↔ ¬ (range.start.val ≤ range.end.val ∧ range.end.val ≤ image.val.length)) ∧
      ∀ field, answer = some field → field.val.length = range.end.val - range.start.val ∧
        ∀ i, i < range.end.val - range.start.val →
          field.val[i]? = byte originals.val (range.start.val + i) image.val[range.start.val + i]? := by
  obtain ⟨start,stop⟩ := range
  simp only at narrow ⊢
  rw [original_field]
  have copy_ : core.ops.range.CloneRange.clone core.clone.CloneUsize ⟨start,stop⟩ = ok ⟨start,stop⟩ := by
    simp [core.ops.range.CloneRange.clone]
  by_cases inside : start.val ≤ stop.val ∧ stop.val ≤ image.val.length
  · obtain ⟨source,get,iss⟩ : ∃ source : Slice Std.U8, core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) image ⟨start,stop⟩ = ok (some source) ∧
        source.val = image.val.slice start.val stop.val := ⟨_,ite_eq_left inside,Slice.from_val _ _⟩
    have ls : source.val.length = stop.val - start.val := by rw [iss]; simp only [List.slice,List.length_take,List.length_drop]; omega
    have at_ : ∀ i, i < stop.val - start.val → source.val[i]? = image.val[start.val + i]? := fun i h => by rw [iss,slice_at,ite_eq_left h]
    obtain ⟨cut,within,split⟩ := boundary (fun w => decide (w.output.end.val ≤ start.val)) originals.val
      (proper.2.imp_of_mem fun {a b} _ mb h e => by
        have := proper.1 b mb; have := proper.1 a ‹_›; simp only [decide_eq_true_eq] at e ⊢; omega)
    obtain ⟨first,find,isf⟩ := Straight.result (core.slice.Slice.partition_point.spec
      original_field.closure.Insts.CoreOpsFunctionFnMutTupleShared2ValidatedWriteBool originals start cut within
      (fun i h => by
        simp only [original_field.closure.Insts.CoreOpsFunctionFnMutTupleShared2ValidatedWriteBool.call_mut,ValidatedRange.impl.end,bind_ok,bind_tc_ok]
        exact congrArg (fun d => ok (d,start)) (split i h)))
    have window := fun x => byte_window originals.val proper cut start.val stop.val x split
    have look : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Row) originals first = ok originals.val[cut]? := by
      rw [← isf]; rfl
    simp only [copy_,get,core.option.Try.branch,find,look,bind_ok,bind_tc_ok]
    by_cases hit : ∃ h : cut < originals.val.length, originals.val[cut].output.start.val < stop.val
    · obtain ⟨hc,hit⟩ := hit
      have test : core.option.Option.is_some_and original_field.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared1ValidatedWriteBool originals.val[cut]? stop = ok true := by
        rw [List.getElem?_eq_getElem hc]; exact congrArg ok (decide_eq_true hit)
      obtain ⟨n,width⟩ : ∃ n, Slice.len source = n := ⟨_,rfl⟩
      have isn : n.val = stop.val - start.val := by rw [← width,Slice.len_val]; exact ls
      have eight : (Array.to_slice_mut scratch).1.val.length = 8 := by
        simp [Array.to_slice_mut]
      obtain ⟨room,back,part,lr⟩ : ∃ (room : Slice Std.U8) (back : Option (Slice Std.U8) → Slice Std.U8),
          core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) (Array.to_slice_mut scratch).1 ⟨n⟩ = ok (some room,back) ∧
            room.val.length = stop.val - start.val :=
        ⟨_,_,ite_eq_left (show n.val ≤ (Array.to_slice_mut scratch).1.val.length by omega),by
          simp only [Slice.from_val,List.slice,List.length_take,List.length_drop]; omega⟩
      obtain ⟨c,copy,same⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 room source (by
        change room.val.length = source.val.length; omega))
      subst same
      have opened : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Row) originals ⟨first⟩ = ok (originals.drop first) := by
        have fit : first.val ≤ originals.val.length := by omega
        simp [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index,fit]
      have rows := Iterator.Yields.ofSlice (originals.drop first) 0
      rw [List.drop_zero] at rows
      have rows := rows.takeWhile original_field.closure_2.Insts.CoreOpsFunctionFnMutTupleShared3Shared1ValidatedWriteBool stop
        (fun w => decide (w.output.start.val < stop.val)) (fun _ _ => rfl)
      rw [show (originals.drop first).val = originals.val.drop cut by simp [isf]] at rows
      have some_ : ∀ w ∈ (originals.val.drop cut).takeWhile (fun w => decide (w.output.start.val < stop.val)),
          start.val < w.output.end.val ∧ w.output.start.val < stop.val := fun w m => by
        refine ⟨?_,of_decide_eq_true (List.all_eq_true.mp List.all_takeWhile w m)⟩
        obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem ((List.takeWhile_sublist _).mem m)
        rw [List.length_drop] at hj
        have := split (cut + j) (by omega)
        rw [decide_eq_false (show ¬ cut + j < cut by omega),decide_eq_false_iff_not] at this
        rw [List.getElem_drop]; omega
      obtain ⟨out,run,lo,ato⟩ := restore_all start stop inside.1 _
        ⟨fun v m => proper.1 v (List.mem_of_mem_drop ((List.takeWhile_sublist _).mem m)),
          proper.2.sublist ((List.takeWhile_sublist _).trans (List.drop_sublist _ _))⟩ some_ _ rows c ls
      simp only [test,bind_ok,bind_tc_ok,ite_true,lift,width,part,uncurry,core.option.Try.branch_mut,copy,opened,core.slice.Slice.iter,
        core.iter.traits.iterator.Iterator.take_while.trait_default,core.iter.traits.iterator.Iterator.take_while.default,run]
      refine ⟨_,_,rfl,by simp [inside],?_⟩
      rintro field ⟨⟩
      refine ⟨lo,fun i h => ?_⟩
      rw [ato i h,window _ (by omega) (by omega),at_ i h]
    · have test : core.option.Option.is_some_and original_field.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared1ValidatedWriteBool originals.val[cut]? stop = ok false := by
        by_cases hc : cut < originals.val.length
        · rw [List.getElem?_eq_getElem hc]; exact congrArg ok (decide_eq_false fun h => hit ⟨hc,h⟩)
        · rw [List.getElem?_eq_none (by omega)]; rfl
      have empty : (originals.val.drop cut).takeWhile (fun w => decide (w.output.start.val < stop.val)) = [] := by
        by_cases hc : cut < originals.val.length
        · rw [List.drop_eq_getElem_cons hc,List.takeWhile_cons,ite_eq_right (by simpa using fun h => hit ⟨hc,h⟩)]
        · rw [List.drop_eq_nil_of_le (by omega)]; rfl
      simp only [test,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]
      refine ⟨_,_,rfl,by simp [inside],?_⟩
      rintro field ⟨⟩
      refine ⟨ls,fun i h => ?_⟩
      rw [at_ i h,← window _ (by omega) (by omega),empty]; rfl
  · have get : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) image ⟨start,stop⟩ = ok none := ite_eq_right inside
    simp only [copy_,get,core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok,bind_tc_ok]
    exact ⟨none,scratch,rfl,by simp [inside],by simp⟩

#print axioms field_exact

end FieldRestore
