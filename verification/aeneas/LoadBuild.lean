import LoadGroups
/-! The LOADs that the driver of an ordinary GNU link asks for: `build_load_segments` returns those of `default_segments`. Taking the permission to execute from a
LOAD whose code is empty changes nothing here, as a LOAD with code has nothing else. -/
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
namespace LoadBuild
open bald_layout_segments SectionLoads LoadGroups

/-- What an ordinary link promises of its sections in their final order. -/
structure Plain (ss : List Section) : Prop where
  /-- Those without memory come last. -/
  front : ∀ (i j : Nat) s t, i < j → ss[i]? = some s → ss[j]? = some t → allocated t = true → allocated s = true
  /-- None is writable and executable. -/
  split : ∀ s ∈ ss, allocated s = true → writable s = true → s.flags &&& 4#u64 = 0#u64
  zeros : ∀ s ∈ ss, allocated s = true → zeroFill s = true → writable s = true

theorem runs_mask (p : Std.U32) : (p &&& 1#u32 = 0#u32) ↔ ¬p.val.testBit 0 = true := by
  have one : (1#u32 : Std.U32).val = 2 ^ 0 := rfl
  rw [UScalar.eq_equiv,UScalar.val_and,one,Nat.and_two_pow]
  cases h : p.val.testBit 0 <;> simp

/-- Everything in a LOAD with code is code. -/
theorem code {r : Grouping} {ss : List Section} {s : Segment} (P : Plain ss) (l : Load r ss s) (ro : r.rosegment = true) (x_ : s.flags.val.testBit 0 = true) {j : Nat} {x : Section}
    (lo : s.first.val ≤ j) (hi : j ≤ s.last.val) (at_ : ss[j]? = some x) : (perm x).val.testBit 0 = true := by
  have live : allocated x = true := by
    obtain ⟨y,-,-,last,al⟩ := l.ends
    rcases Nat.lt_or_ge j s.last.val with lt | ge
    · exact P.front j _ x y lt at_ last al
    · obtain rfl : j = s.last.val := by omega
      rw [last] at at_; exact Option.some.inj at_ ▸ al
  have here : Holds ss s j x := ⟨lo,hi,at_,live⟩
  by_cases w : writes s.flags
  · obtain ⟨k,y,hy,by_⟩ := (l.flags 0).mp x_
    have wy := (l.apart P.zeros k y hy).mp w
    have no := P.split y (List.mem_of_getElem? hy.2.2.1) hy.2.2.2 wy
    exfalso
    revert by_
    unfold perm
    rw [no,wy]; decide
  · rw [l.separate ro w j x here]; exact x_

/-- What the sections of a LOAD with code ask for is code again, or nothing. -/
theorem needed {outsecs : Slice Section} {order : Slice Id} {ss : List Section} (o : Ordered outsecs order ss) (first last : Std.Usize) (inside : first.val ≤ last.val ∧ last.val < ss.length)
    (all : ∀ j x, first.val ≤ j → j ≤ last.val → ss[j]? = some x → (perm x).val.testBit 0 = true) :
    ∃ f, bald_layout_user_placement.needed_permissions first last outsecs order = ok f ∧ (f = 0#u32 ∨ f.val.testBit 0 = true) := by
  have fits := o.fits
  unfold bald_layout_user_placement.needed_permissions bald_layout_user_placement.needed_permissions_loop
  refine SectionLoads.run _ ss.length (fun n a => a.2.val = n ∧ n ≤ ss.length ∧ first.val ≤ n ∧ (a.1 = 0#u32 ∨ a.1.val.testBit 0 = true)) _ ?_ first.val _ ?_
  swap
  · exact ⟨rfl,by omega,Nat.le_refl _,.inl rfl⟩
  rintro n ⟨f,k⟩ ⟨rfl,le,low,good⟩
  simp only at good le low ⊢
  unfold bald_layout_user_placement.needed_permissions_loop.body
  by_cases more : k ≤ last
  swap
  · exact .inr ⟨f,by simp only [more,ite_false],good⟩
  have more_ : k.val ≤ last.val := by rwa [UScalar.le_equiv] at more
  obtain ⟨x,at_⟩ : ∃ x, ss[k.val]? = some x := ⟨_,List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨id,i,f1,f2,f3⟩ := o.fetch k at_
  obtain ⟨k',u1,u2,u3⟩ := up k (by omega)
  left
  refine ⟨(if x.size != 0#u64 then f ||| perm x else f,k'),?_,by omega,u3,by omega,by omega,?_⟩
  · simp only [more,ite_true,f1,f2,f3,perm_exact,bind_ok,u1,u2]
    split <;> simp only [bind_ok,lift]
  · dsimp only
    split
    · right
      rw [UScalar.val_or,Nat.testBit_or,all _ x low more_ at_,Bool.or_true]
    · exact good

/-- Taking the permission to execute from LOADs without code changes nothing. -/
theorem withheld {outsecs : Slice Section} {order : Slice Id} {ss : List Section} (P : Plain ss) (o : Ordered outsecs order ss) {r : Grouping} (ro : r.rosegment = true) (v : Slice Segment)
    (l : ∀ s ∈ v.val, Load r ss s ∧ s.last.val < ss.length) (magic : bald_args_elf.Magic) :
    bald_layout_user_placement.withhold_execution v (outsecs,order) (false,false,magic) = ok v := by
  obtain ⟨_,_,_,_,_,_,x'⟩ := consts
  unfold bald_layout_user_placement.withhold_execution bald_layout_user_placement.withhold_execution_loop1
  simp only [Bool.false_eq_true,ite_false]
  suffices h : ∃ b, loop (fun (a : Slice Segment × Std.Usize) => bald_layout_user_placement.withhold_execution_loop1.body outsecs order a.1 a.2) (v,0#usize) = ok b ∧ b = v by
    obtain ⟨b,run,rfl⟩ := h; exact run
  refine SectionLoads.run _ v.val.length (fun n a => a.2.val = n ∧ n ≤ v.val.length ∧ a.1 = v) _ ?_ 0 _ ⟨rfl,Nat.zero_le _,rfl⟩
  rintro n ⟨w,k⟩ ⟨rfl,le,rfl⟩
  simp only at le ⊢
  have len : (Slice.len w).val = w.val.length := by simp
  unfold bald_layout_user_placement.withhold_execution_loop1.body
  by_cases more : k < Slice.len w
  swap
  · exact .inr ⟨w,by simp only [more,ite_false],rfl⟩
  have lt : k.val < w.val.length := by rwa [UScalar.lt_equiv,len] at more
  have at_ := List.getElem?_eq_getElem lt
  have room := w.property
  obtain ⟨k',u1,u2,u3⟩ := up k (by omega)
  obtain ⟨load,inside⟩ := l _ (List.getElem_mem lt)
  left
  refine ⟨(w,k'),?_,lt,u3,lt,rfl⟩
  simp only [more,ite_true,LoopRun.peek at_,x',lift,bind_ok]
  by_cases x_ : (w.val[k.val]).flags &&& 1#u32 = 0#u32
  · simp only [x_,bne_self_eq_false,Bool.false_eq_true,ite_false,bind_ok,u1,u2]
  have x' : ((w.val[k.val]).flags &&& 1#u32 != 0#u32) = true := by simpa using x_
  have code_ := by_contra fun n => x_ ((runs_mask _).mpr n)
  obtain ⟨f,run,good⟩ := needed o _ _ ⟨by obtain ⟨_,_,h,_⟩ := load.starts; exact h,inside⟩ fun j x lo hi at_ => code P load ro code_ lo hi at_
  simp only [x',ite_true,run,bind_ok]
  rcases good with rfl | good
  · simp only [bne_self_eq_false,Bool.false_eq_true,ite_false,bind_ok,u1,u2]
  · have no : ¬(f &&& 1#u32 = 0#u32) := fun h => (runs_mask f).mp h good
    by_cases z : f = 0#u32
    · rw [z] at good; exact absurd good (by decide)
    · have z : (f != 0#u32) = true := by simpa using z
      simp only [z,no,ite_true,ite_false,bind_ok,u1,u2]

/-- **`build_load_segments` returns the LOADs of `default_segments`** for a link in GNU mode without a script and without `--section-start`. -/
theorem built {outsecs : Slice Section} {order : Slice Id} {ss : List Section} (P : Plain ss) (o : Ordered outsecs order ss) (diagnostics : bald_args_diagnostics.Diagnostics)
    (arch : bald_elf_types.Arch) (headerless xosegment scriptless : Bool) (page base : Std.U64) (starts : Slice (String × Std.U64)) (none_ : starts.val = []) :
    ∃ v, default_segments outsecs order ⟨false,scriptless,true,xosegment,false⟩ = ok v ∧ Loads ⟨false,scriptless,true,xosegment,false⟩ ss ss.length v.val ∧
      build_load_segments diagnostics outsecs order (.Normal,arch,headerless) true page starts (false,false,xosegment) (false,none,scriptless,base) = ok (v,false) := by
  obtain ⟨v,run,loads⟩ := grouped ⟨false,scriptless,true,xosegment,false⟩ outsecs order ss o rfl
  refine ⟨v,run,loads,?_⟩
  obtain rfl : starts = Slice.new _ := (Slice.eq_iff _ _).mpr (by rw [none_]; rfl)
  have normal : bald_args_elf.Magic.Insts.CoreCmpPartialEqMagic.eq .Normal .Normal = ok true := by
    simp [bald_args_elf.Magic.Insts.CoreCmpPartialEqMagic.eq]
  have same : core.cmp.PartialEq.ne.trait_default bald_args_elf.Magic.Insts.CoreCmpPartialEqMagic .Normal .Normal = ok false := by
    simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,normal]
  have nobody {T F : Type} (f : core.ops.function.FnMut F T Bool) (c : F) : ∃ r, core.slice.iter.IteratorSliceIter.any f ⟨Slice.new T,0⟩ c = ok (false,r) := by
    unfold core.slice.iter.IteratorSliceIter.any core.iter.traits.iterator.Iterator.any.default core.iter.traits.iterator.Iterator.find.default
    rw [loop.eq_def]
    dsimp only
    simp [core.slice.iter.IteratorSliceIter.next]
  have empty_ : core.slice.Slice.is_empty (Slice.new (String × Std.U64)) = ok true := by simp [core.slice.Slice.is_empty]
  have first : core.slice.Slice.iter (Slice.new (String × Std.U64)) = ok ⟨Slice.new _,0⟩ := rfl
  obtain ⟨it,nobody⟩ := nobody build_load_segments.closure.Insts.CoreOpsFunctionFnMutTupleShared5PairStringU64Bool ()
  have kept := withheld P o (r := ⟨false,scriptless,true,xosegment,false⟩) rfl v.slice loads.each .Normal
  unfold build_load_segments
  dsimp only
  have starts_ : (if scriptless = true then (do
      let i ← core.slice.Slice.iter (Slice.new (String × Std.U64))
      let (b1,_) ← core.slice.iter.IteratorSliceIter.any build_load_segments.closure.Insts.CoreOpsFunctionFnMutTupleShared5PairStringU64Bool i ()
      if b1 then bald_layout_builtin_segments.empty_rodata_start_ignored outsecs order (arch,.Normal,headerless) else ok false) else ok false) = ok false := by
    cases scriptless
    · rfl
    · simp only [ite_true,first,nobody,bind_ok,uncurry,Bool.false_eq_true,ite_false]
  have either_ : (if xosegment = true then ok true else ok false : Result Bool) = ok xosegment := by cases xosegment <;> rfl
  simp only [Bool.false_eq_true,ite_false,ite_true,starts_,either_,normal,same,empty_,run,kept,bind_ok,lift,core.bool.Bool.then,core.option.Option.as_deref,core.option.Option.unwrap_or,
    core.option.Option.is_none,core.option.Option.is_some,alloc.vec.Vec.deref_mut,Option.isNone,Option.isSome,uncurry]

#print axioms built

end LoadBuild
