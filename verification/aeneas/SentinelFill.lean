import TrapFill

/-! The two pointers that Bald writes around a list of constructors or destructors: all ones in front, and zeros at the end. It touches nothing else. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_write_image
open PartialLoop (Gives)
open TrapFill (index_is range_of)
open EditedBytes (range_edited)
open LinkBytes (bytes)
open PeLink.Meaning (Edited)
open core.iter.traits.iterator
namespace SentinelFill
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev List_ := bald_pe_write_symbols.symbols.RuntimeList

/-- The size of the output section that the list ends in, without room for patches. -/
def Used (p : bald_pe_write_prepare.Prepared (σ := σ)) (out : bald_pe_write_types.OutputSectionId) (n : Nat) : Prop :=
  (∃ r : Std.U64 × Std.U64, p.reserves.val[UScalar.val (ty := .U32) out]? = some r ∧ r.2.val ≠ 0 ∧ n = r.1.val) ∨ ∃ s, p.original_size out = ok s ∧ n = s.val

/-- One of the two pointers of a list: where it starts, or right before the end of its section. -/
def Pointer (p : bald_pe_write_prepare.Prepared (σ := σ)) (e : Nat × Nat) : Prop :=
  ∃ list : List_, (p.symbols.ctor_list = some list ∨ p.symbols.dtor_list = some list) ∧ ∃ s, p.outsecs.val[UScalar.val (ty := .U32) list.out]? = some s ∧
    e.2 = (if p.i386 then 4 else 8) ∧ (e.1 = (s.file_off.val+list.start.val)%2^64 ∨ ∃ n, Used p list.out n ∧ e.1+e.2 = (s.file_off.val+n)%2^64)

private theorem flat {I J A B : Type} {it : Iterator I A} {into : core.iter.traits.collect.IntoIterator A B J} {xs : List B} {t}
    (h : (IteratorFlatMap it into (core.iter.adapters.flatten.Flatten.identity A)).Yields t xs) : (IteratorFlatten it into into.iteratorInst).Yields ⟨t.outer,t.inner⟩ xs := by
  induction h with
  | @nil s t stop =>
    refine .nil (t := ⟨t.outer,t.inner⟩) ?_
    change core.iter.adapters.flatten.FlatMap.next _ _ _ _ = _ at stop
    change core.iter.adapters.flatten.Flatten.next _ _ _ _ = _
    unfold core.iter.adapters.flatten.Flatten.next
    simp [stop]
  | @cons s t x xs step _ ih =>
    refine .cons ?_ ih
    change core.iter.adapters.flatten.FlatMap.next _ _ _ _ = _ at step
    change core.iter.adapters.flatten.Flatten.next _ _ _ _ = _
    unfold core.iter.adapters.flatten.Flatten.next
    simp [step]

private theorem option_yields {α : Type} (a : Option α) : (IteratorIntoIterOption α).Yields ⟨a⟩ a.toList := by
  cases a with
  | none => exact .nil (t := ⟨none⟩) rfl
  | some x => exact .cons (t := ⟨none⟩) rfl (.nil (t := ⟨none⟩) rfl)

private theorem lists (a b : Option List_) : ∃ xs, (IteratorFlatten (IteratorIntoIterArray (Option List_) 2#usize) (core.iter.traits.collect.IntoIteratorOption List_)
    (IteratorIntoIterOption List_)).Yields ⟨some ⟨[a,b]⟩,none⟩ xs ∧ ∀ x ∈ xs, a = some x ∨ b = some x := by
  obtain ⟨yss,all,yields⟩ := YieldLoop.flatMap (fun (x : Option List_) ys => ys = x.toList) () (into := core.iter.traits.collect.IntoIteratorOption List_)
    (fn := core.iter.adapters.flatten.Flatten.identity (Option List_)) (Iterator.Yields.ofArray 2#usize [a,b])
    fun x _ => ⟨x,⟨x⟩,x.toList,rfl,rfl,option_yields x,rfl⟩
  refine ⟨_,flat yields,?_⟩
  cases all with
  | cons one rest =>
    cases rest with
    | cons two rest =>
      cases rest
      subst one two
      intro x mem
      simpa [eq_comm] using mem

private theorem size64 : UScalar.size .U64 = 2^64 := by rw [UScalar.size_def]; rfl

/-! Sums and differences are the same in both modes of overflow checks, up to 2^64. -/
theorem added {x y z : Std.U64} (h : (x+y : Result Std.U64) = ok z) : z.val = (x.val+y.val)%2^64 := by
  have := UScalar.add_equiv x y
  rw [h] at this
  simp at this
  have lt : z.val < 2^64 := z.bv.isLt
  rw [Nat.mod_eq_of_lt (by omega)]; omega
theorem added' {x y z : Std.U64} (h : lift (Std.U64.wrapping_add x y) = ok z) : z.val = (x.val+y.val)%2^64 := by
  obtain rfl : Std.U64.wrapping_add x y = z := by simpa [lift] using h
  rw [Std.U64.wrapping_add_val_eq,size64]
theorem less {x y z : Std.U64} (h : (x-y : Result Std.U64) = ok z) : (z.val+y.val)%2^64 = x.val := by
  have := UScalar.sub_equiv x y
  rw [h] at this
  simp at this
  have lt : x.val < 2^64 := x.bv.isLt
  rw [Nat.mod_eq_of_lt (by omega)]; omega
theorem less' {x y z : Std.U64} (h : lift (Std.U64.wrapping_sub x y) = ok z) : (z.val+y.val)%2^64 = x.val := by
  obtain rfl : Std.U64.wrapping_sub x y = z := by simpa [lift] using h
  have lt : x.val < 2^64 := x.bv.isLt
  have lt' : y.val < 2^64 := y.bv.isLt
  rw [Std.U64.wrapping_sub_val_eq,size64]
  omega

theorem got {α : Type} {v : Slice α} {i : Std.Usize} {o} (h : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) v i = ok o) : o = v.val[i.val]? := by
  exact (YieldLoop.same_value (show ok v.val[i.val]? = ok o from h)).symm

theorem pointers {file file' : Slice Std.U8} {p : bald_pe_write_prepare.Prepared (σ := σ)} {r} (run : write_list_sentinels file p = ok (r,file')) :
    ∃ edits, Edited (bytes file.val) (bytes file'.val) edits ∧ ∀ e ∈ edits, Pointer p e := by
  unfold write_list_sentinels at run
  obtain ⟨it,hi,run⟩ := PartialLoop.bound run
  obtain ⟨en,he,run⟩ := PartialLoop.bound run
  obtain rfl : (⟨[p.symbols.ctor_list,p.symbols.dtor_list]⟩ : core.array.iter.IntoIter _ _) = it := by simpa [core.array.iter.IntoIter.into_iter,Array.make] using hi
  obtain rfl : (⟨some ⟨[p.symbols.ctor_list,p.symbols.dtor_list]⟩,none⟩ : core.iter.adapters.flatten.Flatten _ _ _ _) = en := by simpa [Iterator.flatten.default] using he
  obtain ⟨xs,yields,are⟩ := lists p.symbols.ctor_list p.symbols.dtor_list
  unfold write_list_sentinels_loop at run
  refine YieldLoop.along yields (fun i f => (i,f)) (fun _ f => ∃ edits, Edited (bytes file.val) (bytes f.val) edits ∧ ∀ e ∈ edits, Pointer p e)
    (post := fun r => ∃ edits, Edited (bytes file.val) (bytes r.2.val) edits ∧ ∀ e ∈ edits, Pointer p e) ?_ ?_ ⟨[],.refl,by simp⟩ _ run
  · intro i j list f before next own inv
    have own := are _ own
    dsimp only
    unfold write_list_sentinels_loop.body
    change core.iter.adapters.flatten.Flatten.next _ _ _ i = _ at next
    simp only [next,bind_ok,bind_tc_ok,uncurry_apply_pair]
    refine Gives.step fun k hk => Gives.step fun o ho => ?_
    have ho := got ho
    cases o with
    | none =>
      simp only [core.option.Option.Insts.AnyhowContextTNever.context,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok]
      exact Gives.step fun _ _ => Gives.ret inv
    | some s =>
    simp only [core.option.Option.Insts.AnyhowContextTNever.context,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok]
    refine Gives.step fun w hw => Gives.step fun i8 h8 => Gives.step fun r1 h1 => ?_
    have wide : w.val = if p.i386 then 4 else 8 := by
      split at hw <;> rename_i h <;> rw [← YieldLoop.same_value hw] <;> simp [h]
    have sum : i8.val = (s.file_off.val+list.start.val)%2^64 := by first | exact added h8 | exact added' h8
    rw [index_is hk] at ho
    have here : p.outsecs.val[UScalar.val (ty := .U32) list.out]? = some s := by simpa [alloc.vec.Vec.deref] using ho.symm
    cases r1 with
    | Err e =>
      simp only [bind_ok,bind_tc_ok]
      exact Gives.step fun _ _ => Gives.ret inv
    | Ok rng =>
    simp only [bind_ok,bind_tc_ok]
    obtain ⟨sv,ev⟩ := range_of h1
    refine Gives.step fun ⟨t,back⟩ cut => ?_
    refine Gives.step fun t' fill => ?_
    have len : t'.val.length = t.val.length := by
      obtain ⟨_,run,same,_⟩ := Straight.result (core.slice.Slice.fill.spec core.clone.CloneU8 t 255#u8 (by simp))
      cases YieldLoop.same_value (fill.symm.trans run)
      exact same
    obtain ⟨edits,edited,all⟩ := inv
    have first := edited.trans (range_edited cut len)
    have good : ∀ e ∈ edits ++ [(rng.start.val,rng.end.val-rng.start.val)], Pointer p e := by
      intro e mem
      rcases List.mem_append.mp mem with mem | mem
      · exact all e mem
      · rw [List.mem_singleton.mp mem]
        exact ⟨list,own,s,here,by dsimp only; omega,.inl (sv.trans sum)⟩
    refine Gives.step fun o hr => Gives.step fun o' hf => Gives.step fun n hn => Gives.step fun used hu => ?_
    have used_ : Used p list.out used.val := by
      have hr := got hr
      rw [index_is hk] at hr
      have hr : o = p.reserves.val[UScalar.val (ty := .U32) list.out]? := by simpa [alloc.vec.Vec.deref] using hr
      cases o with
      | none =>
        obtain rfl : none = o' := by simpa [core.option.Option.filter] using hf
        obtain rfl : n = used := by simpa [core.option.Option.map_or] using hu
        exact .inr ⟨n,hn,rfl⟩
      | some r =>
        obtain ⟨a,b⟩ := r
        by_cases zero : b.val = 0
        · obtain rfl : b = 0#u64 := UScalar.eq_of_val_eq zero
          obtain rfl : none = o' := by
            simpa [core.option.Option.filter,write_list_sentinels.closure.Insts.CoreOpsFunctionFnOnceTupleShared4Shared3PairU64U64Bool,
              write_list_sentinels.closure.Insts.CoreOpsFunctionFnOnceTupleShared4Shared3PairU64U64Bool.call_once] using hf
          obtain rfl : n = used := YieldLoop.same_value hu
          exact .inr ⟨n,hn,rfl⟩
        · have no : (b != 0#u64) = true := bne_iff_ne.mpr fun e => zero (by rw [e]; rfl)
          have hf : some (a,b) = o' := by
            simpa [core.option.Option.filter,write_list_sentinels.closure.Insts.CoreOpsFunctionFnOnceTupleShared4Shared3PairU64U64Bool,
              write_list_sentinels.closure.Insts.CoreOpsFunctionFnOnceTupleShared4Shared3PairU64U64Bool.call_once,no] using hf
          subst hf
          obtain rfl : a = used := YieldLoop.same_value hu
          exact .inl ⟨(a,b),hr.symm,zero,rfl⟩
    refine Gives.step fun i11 h11 => Gives.step fun i12 h12 => ?_
    obtain rfl : UScalar.cast .U64 w = i12 := YieldLoop.same_value h12
    refine Gives.step fun i13 h13 => Gives.step fun r2 h2 => ?_
    cases r2 with
    | Err e =>
      simp only [bind_ok,bind_tc_ok]
      exact Gives.step fun _ _ => Gives.ret ⟨_,first,good⟩
    | Ok rng2 =>
    simp only [bind_ok,bind_tc_ok]
    obtain ⟨sv2,ev2⟩ := range_of h2
    refine Gives.step fun ⟨t2,back2⟩ cut2 => ?_
    refine Gives.step fun t3 fill2 => ?_
    have len2 : t3.val.length = t2.val.length := by
      obtain ⟨_,run,same,_⟩ := Straight.result (core.slice.Slice.fill.spec core.clone.CloneU8 t2 0#u8 (by simp))
      cases YieldLoop.same_value (fill2.symm.trans run)
      exact same
    refine Gives.ret ⟨_,rfl,_,first.trans (range_edited cut2 len2),fun e mem => ?_⟩
    rcases List.mem_append.mp mem with mem | mem
    · exact good e mem
    · rw [List.mem_singleton.mp mem]
      refine ⟨list,own,s,here,by dsimp only; omega,.inr ⟨_,used_,?_⟩⟩
      have back_ : (i13.val+(UScalar.cast .U64 w).val)%2^64 = i11.val := by first | exact less h13 | exact less' h13
      have sum2 : i11.val = (s.file_off.val+used.val)%2^64 := by first | exact added h11 | exact added' h11
      have cast_ : (UScalar.cast .U64 w).val = w.val := by
        rw [UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (by rw [wide]; split <;> decide)
      dsimp only
      have small : rng2.end.val < 2^64 := Nat.lt_of_lt_of_le rng2.end.bv.isLt (Nat.pow_le_pow_right (by decide) (by have := System.Platform.numBits_eq; simp [UScalarTy.numBits]))
      rw [← sum2,← back_,cast_,Nat.mod_eq_of_lt (by omega)]
      omega
  · intro i j f next inv
    dsimp only
    unfold write_list_sentinels_loop.body
    change core.iter.adapters.flatten.Flatten.next _ _ _ i = _ at next
    simp only [next,bind_ok,bind_tc_ok,uncurry_apply_pair]
    exact Gives.ret inv

#print axioms pointers
end SentinelFill
