import TraceJoined

/-! Where the functions of the joined table start. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_sframe TraceRead TraceSteps TraceTable TraceLoop
namespace TraceStarts
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- The address of a symbol, unless Bald still has to find it. -/
def valueOf (values : Slice (Slice bald_input_types.SymbolValue)) (flags : Slice (Slice Std.U8)) (file sym : Nat) : Option Nat := do
  let v ← (← values.val[file]?).val[sym]?
  let f ← (← flags.val[file]?).val[sym]?
  if (f &&& bald_input_types.symbol_flags.DEFERRED) = 0#u8 then some v.val else none

theorem slice_step {T : Type} (s : Slice T) (k : Nat) :
    core.slice.iter.IteratorSliceIter.next ⟨s,k⟩ = ok (s.val[k]?,if k < s.val.length then ⟨s,k+1⟩ else ⟨s,k⟩) := by
  unfold core.slice.iter.IteratorSliceIter.next
  by_cases h : k < s.val.length
  · rw [dite_eq_left (by simpa using h),ite_eq_left h,List.getElem?_eq_getElem h]; rfl
  · rw [dite_eq_right (by simpa using h),ite_eq_right h,List.getElem?_eq_none (by omega)]

theorem size32 (a : Std.U32) : (UScalar.cast .Usize a).val = a.val := by
  rw [UScalar.cast_val_eq]
  refine Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a.bv.isLt (Nat.pow_le_pow_right (by decide) ?_))
  rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits,h]

/-- The linker's own functions, from the `k`th on. -/
theorem own_ok {outsecs : Slice bald_layout_merge_types.OutputSection} {made : Slice Synthetic} {first : Nat} {out : alloc.vec.Vec (Std.U64 × Std.Usize)}
    (room : ∀ f ∈ made.val, ∀ o : bald_layout_merge_types.OutputSection, outsecs.val[f.section.val]? = some o → o.addr.val+f.offset.val < 2^64) :
    ∀ (n k : Nat) (v : alloc.vec.Vec (Std.U64 × Std.Usize)), made.val.length = k+n → v.val.length = first+k →
      loop (fun (x : core.slice.iter.Iter Synthetic × alloc.vec.Vec (Std.U64 × Std.Usize)) => starts_loop0_loop0.body outsecs x.1 x.2) (⟨made,k⟩,v) = ok out →
      ∃ new, out.val = v.val++new ∧ new.length = n ∧ ∀ j f, made.val[k+j]? = some f → ∃ s i o, new[j]? = some (s,i) ∧ i.val = first+k+j ∧
        outsecs.val[f.section.val]? = some o ∧ s.val = o.addr.val+f.offset.val := by
  intro n
  induction n with
  | zero =>
    intro k v len _ ran
    have body : starts_loop0_loop0.body outsecs ⟨made,k⟩ v = ok (.done v) := by
      unfold starts_loop0_loop0.body
      rw [slice_step,List.getElem?_eq_none (by omega),bind_ok]; rfl
    rw [LoopRounds.last body] at ran
    cases ok_inj ran
    refine ⟨[],by simp,rfl,fun j f h => ?_⟩
    have := (List.getElem?_eq_some_iff.mp h).1; omega
  | succ n ih =>
    intro k v len long ran
    obtain ⟨f,here⟩ : ∃ f, made.val[k]? = some f := ⟨_,List.getElem?_eq_getElem (by omega)⟩
    have one : ∀ c, starts_loop0_loop0.body outsecs ⟨made,k⟩ v = ok c → ∃ v' s i o, c = .cont (⟨made,k+1⟩,v') ∧ v'.val = v.val++[(s,i)] ∧ i.val = v.val.length ∧
        outsecs.val[f.section.val]? = some o ∧ s.val = o.addr.val+f.offset.val := by
      intro c body
      unfold starts_loop0_loop0.body at body
      replace body := peel (slice_step made k) body
      rw [here,ite_eq_left (show k < made.val.length by omega)] at body
      obtain ⟨i,isI,body⟩ := bound body
      obtain ⟨o,isO,body⟩ := bound body
      have isO := got isO
      have same : i.val = f.section.val := by
        rw [← ok_inj isI]; exact size32 _
      rw [same] at isO
      obtain ⟨s,s1,w1,v1⟩ := Straight.plus64 o.addr f.offset (by have := room f (List.mem_of_getElem? here) o isO; scalar_tac)
      take body as s1 w1
      obtain ⟨v',push,body⟩ := bound body
      exact ⟨v',s,_,o,(ok_inj body).symm,pushed push,by simp,isO,v1⟩
    rcases round ran with body | ⟨⟨it2,v2⟩,body,rest⟩ <;> obtain ⟨v',s,i,o,is,grown,num,isO,isS⟩ := one _ body
    · cases is
    cases is
    obtain ⟨new,out_,count,each⟩ := ih (k+1) v2 (by omega) (by rw [grown]; simp; omega) rest
    refine ⟨(s,i)::new,by rw [out_,grown]; simp,by simp [count],fun j g h => ?_⟩
    cases j with
    | zero =>
      rw [Nat.add_zero,here] at h; cases h
      exact ⟨s,i,o,rfl,by omega,isO,isS⟩
    | succ j =>
      obtain ⟨a,b,o',h1,h2,h3⟩ := each j g (by rw [← h]; congr 1; omega)
      exact ⟨a,b,o',h1,by omega,h3⟩

theorem broken3 {F G β τ : Type} {f : core.convert.From G F} {e : core.result.Result Never F} {c : ControlFlow τ (core.result.Result β G)}
    (ran : (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual β f e >>= fun r => ok (.done r)) = ok c) :
    ∃ e, c = .done (.Err e) := by
  cases e with
  | Ok x => cases x
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at ran
    obtain ⟨r,h,ran⟩ := bound ran
    obtain ⟨g,_,h⟩ := bound h
    cases ok_inj h
    exact ⟨g,(ok_inj ran).symm⟩

theorem deref_val {T : Type} (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]

/-- Each function of an input, from the `k`th on, and then the linker's own. -/
theorem functions_loop {outsecs : Slice bald_layout_merge_types.OutputSection} {values : Slice (Slice bald_input_types.SymbolValue)} {flags : Slice (Slice Std.U8)}
    {made : alloc.vec.Vec Synthetic} {fdes : Slice Fde} {out : alloc.vec.Vec (Std.U64 × Std.Usize)}
    (room : ∀ f ∈ made.val, ∀ o : bald_layout_merge_types.OutputSection, outsecs.val[f.section.val]? = some o → o.addr.val+f.offset.val < 2^64) :
    ∀ (n k : Nat) (v : alloc.vec.Vec (Std.U64 × Std.Usize)), fdes.val.length = k+n → v.val.length = k →
      loop (fun (x : core.slice.iter.Iter Fde × alloc.vec.Vec (Std.U64 × Std.Usize)) => starts_loop0.body made outsecs values flags x.1 x.2) (⟨fdes,k⟩,v) = ok (.Ok out) →
      ∃ new own, out.val = v.val++new++own ∧ new.length = n ∧ own.length = made.val.length ∧
        (∀ j f, fdes.val[k+j]? = some f → ∃ s i a, new[j]? = some (s,i) ∧ i.val = k+j ∧ valueOf values flags f.section.file.val f.sym.val = some a ∧
          s.val = (((a : Int)+f.addend.val)%2^64).toNat) ∧
        ∀ j f, made.val[j]? = some f → ∃ s i o, own[j]? = some (s,i) ∧ i.val = k+n+j ∧ outsecs.val[f.section.val]? = some o ∧ s.val = o.addr.val+f.offset.val := by
  intro n
  induction n with
  | zero =>
    intro k v len long ran
    have body : ∃ c, starts_loop0.body made outsecs values flags ⟨fdes,k⟩ v = ok c := by
      rcases round ran with body | ⟨_,body,_⟩ <;> exact ⟨_,body⟩
    obtain ⟨c,body⟩ := body
    have body' := body
    unfold starts_loop0.body at body
    replace body := peel (slice_step fdes k) body
    rw [List.getElem?_eq_none (by omega)] at body
    obtain ⟨it,isIt,body⟩ := bound body
    obtain ⟨all_,rest,body⟩ := bound body
    cases ok_inj body
    rw [LoopRounds.last body'] at ran
    cases core.result.Result.Ok.inj (ok_inj ran)
    have isIt : it = ⟨made.deref,0⟩ := by
      rw [← ok_inj isIt]
    subst isIt
    unfold starts_loop0_loop0 at rest
    obtain ⟨own,h1,h2,h3⟩ := own_ok (made := made.deref) (first := k) (by rw [deref_val]; exact room) made.val.length 0 v (by rw [deref_val]; omega) (by omega) rest
    refine ⟨[],own,by rw [h1]; simp,rfl,h2,fun j f h => ?_,fun j f h => ?_⟩
    · have := (List.getElem?_eq_some_iff.mp h).1; omega
    · obtain ⟨s,i,o,a,b,c,d⟩ := h3 j f (by rw [Nat.zero_add,deref_val]; exact h)
      exact ⟨s,i,o,a,by omega,c,d⟩
  | succ n ih =>
    intro k v len long ran
    obtain ⟨f,here⟩ : ∃ f, fdes.val[k]? = some f := ⟨_,List.getElem?_eq_getElem (by omega)⟩
    have one : ∀ c, starts_loop0.body made outsecs values flags ⟨fdes,k⟩ v = ok c → (∃ e, c = .done (.Err e)) ∨ ∃ v' s i a, c = .cont (⟨fdes,k+1⟩,v') ∧ v'.val = v.val++[(s,i)] ∧
        i.val = v.val.length ∧ valueOf values flags f.section.file.val f.sym.val = some a ∧ s.val = (((a : Int)+f.addend.val)%2^64).toNat := by
      intro c body
      unfold starts_loop0.body at body
      replace body := peel (slice_step fdes k) body
      rw [here,ite_eq_left (show k < fdes.val.length by omega)] at body
      obtain ⟨fi,isF,body⟩ := bound body
      obtain ⟨file,isFile,body⟩ := bound body
      replace body := peel (m := lift _) rfl body
      obtain ⟨vs,isVs,body⟩ := bound body
      obtain ⟨o,isO,body⟩ := bound body
      obtain ⟨value,isValue,body⟩ := bound body
      obtain ⟨r,isR,body⟩ := bound body
      rcases asked2 body fun _ => broken3 with no | ⟨a,is,body'⟩
      · exact .inl no
      clear body; rename' body' => body
      subst is
      replace body := peel (m := lift _) rfl body
      obtain ⟨v',push,body⟩ := bound body
      refine .inr ⟨v',_,_,a.val,(ok_inj body).symm,pushed push,by simp,?_,?_⟩
      · have isVs := got isVs
        have fileIs : file.val = f.section.file.val := by
          rw [← ok_inj isFile,← ok_inj isF]; exact size32 _
        have isO : vs.val[f.sym.val]? = o := by
          rw [show core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_input_types.SymbolValue) vs (UScalar.cast .Usize f.sym) = ok vs.val[(UScalar.cast .Usize f.sym).val]? by
            simp [core.slice.Slice.get,core.slice.index.Usize.get],size32] at isO
          exact ok_inj isO
        have isA : value = some a := by
          unfold core.option.Option.Insts.AnyhowContextTNever.context at isR
          cases value with
          | none => cases ok_inj isR
          | some x => cases ok_inj isR; rfl
        subst isA
        cases o with
        | none => simp [core.option.Option.and_then] at isValue
        | some x =>
          simp only [core.option.Option.and_then,starts.closure.Insts.CoreOpsFunctionFnOnceTupleShared6SymbolValueOptionU64.call_once] at isValue
          obtain ⟨fs,g1,isValue⟩ := bound isValue
          obtain ⟨flag,g2,isValue⟩ := bound isValue
          have g1 := got g1
          have g2 := got g2
          rw [size32] at g2
          unfold bald_input_types.SymbolValue.get at isValue
          replace isValue := peel (m := lift _) rfl isValue
          split at isValue
          · cases ok_inj isValue
          · rename_i zero
            cases ok_inj isValue
            have zero : (flag &&& bald_input_types.symbol_flags.DEFERRED) = 0#u8 := UScalar.eq_of_val_eq (by simpa using zero)
            rw [fileIs] at isVs g1
            unfold valueOf
            simp only [isVs,isO,g1,g2,Option.bind_eq_bind,Option.bind_some,zero,ite_true]
      · rw [U64.wrapping_add_signed,UScalar.wrapping_add_signed_val_eq]; simp only [UScalar.size,UScalarTy.numBits]; norm_cast
    rcases round ran with body | ⟨⟨it2,v2⟩,body,rest⟩ <;> rcases one _ body with ⟨_,no⟩ | ⟨v',s,i,a,is,grown,num,isA,isS⟩
    · cases no
    · cases is
    · cases no
    cases is
    obtain ⟨new,own,out_,count,count2,each,others⟩ := ih (k+1) v2 (by omega) (by rw [grown]; simp; omega) rest
    refine ⟨(s,i)::new,own,by rw [out_,grown]; simp,by simp [count],count2,fun j g h => ?_,fun j g h => ?_⟩
    · cases j with
      | zero =>
        rw [Nat.add_zero,here] at h; cases h
        exact ⟨s,i,a,rfl,by omega,isA,isS⟩
      | succ j =>
        obtain ⟨a,b,o',h1,h2,h3⟩ := each j g (by rw [← h]; congr 1; omega)
        exact ⟨a,b,o',h1,by omega,h3⟩
    · obtain ⟨s,i,o,a,b,c⟩ := others j g h
      exact ⟨s,i,o,a,by omega,c⟩

/-- Every function has its address and its number. -/
theorem starts_ok {plan : Plan} {outsecs : Slice bald_layout_merge_types.OutputSection} {values : Slice (Slice bald_input_types.SymbolValue)} {flags : Slice (Slice Std.U8)}
    {out : alloc.vec.Vec (Std.U64 × Std.Usize)} (small : plan.fdes.val.length+plan.synthetic.val.length ≤ Std.Usize.max)
    (room : ∀ f ∈ plan.synthetic.val, ∀ o : bald_layout_merge_types.OutputSection, outsecs.val[f.section.val]? = some o → o.addr.val+f.offset.val < 2^64)
    (ran : starts plan outsecs values flags = ok (.Ok out)) :
    out.val.length = plan.fdes.val.length+plan.synthetic.val.length ∧
      (∀ (j : Nat) (f : Fde), plan.fdes.val[j]? = some f → ∃ (s : Std.U64) (i : Std.Usize) (a : Nat), out.val[j]? = some (s,i) ∧ i.val = j ∧ valueOf values flags f.section.file.val f.sym.val = some a ∧
        s.val = (((a : Int)+f.addend.val)%2^64).toNat) ∧
      ∀ (j : Nat) (f : Synthetic), plan.synthetic.val[j]? = some f → ∃ (s : Std.U64) (i : Std.Usize) (o : bald_layout_merge_types.OutputSection), out.val[plan.fdes.val.length+j]? = some (s,i) ∧ i.val = plan.fdes.val.length+j ∧
        outsecs.val[f.section.val]? = some o ∧ s.val = o.addr.val+f.offset.val := by
  unfold starts at ran
  dsimp only at ran
  obtain ⟨n,s1,w1,_⟩ := Straight.plusSize (alloc.vec.Vec.len plan.fdes) (alloc.vec.Vec.len plan.synthetic) (by simpa using small)
  take ran as s1 w1
  obtain ⟨it,isIt,ran⟩ := bound ran
  have isIt : it = ⟨plan.fdes.deref,0⟩ := by rw [← ok_inj isIt]
  subst isIt
  unfold starts_loop0 at ran
  obtain ⟨new,own,h1,h2,h3,h4,h5⟩ := functions_loop room plan.fdes.val.length 0 _ (by rw [deref_val]; omega) (by simp [alloc.vec.Vec.with_capacity]) ran
  have h1 : out.val = new++own := by rw [h1]; simp [alloc.vec.Vec.with_capacity]
  refine ⟨by rw [h1,List.length_append,h2,h3],fun j f h => ?_,fun j f h => ?_⟩
  · obtain ⟨s,i,a,b,c,d,e⟩ := h4 j f (by rw [Nat.zero_add,deref_val]; exact h)
    exact ⟨s,i,a,by rw [h1,List.getElem?_append_left (List.getElem?_eq_some_iff.mp b).1]; exact b,by omega,d,e⟩
  · obtain ⟨s,i,o,b,c,d,e⟩ := h5 j f h
    exact ⟨s,i,o,by rw [h1,List.getElem?_append_right (by omega),show plan.fdes.val.length+j-new.length = j by omega]; exact b,by omega,d,e⟩

#print axioms functions_loop
#print axioms starts_ok
end TraceStarts
