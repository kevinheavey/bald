import SectionLoads

/-! Which LOADs get a program header, and where the file then ends. -/
open Aeneas Aeneas.Std Result
namespace LoadCounts
open bald_layout_segments SectionLoads
set_option linter.unusedSimpArgs false

/-- Some section of the LOAD owns memory in it. -/
def maps (ss : List Section) (s : Segment) : Bool := ((ss.take (s.last.val + 1)).drop s.first.val).any owns

theorem maps_iff (ss : List Section) (s : Segment) :
    maps ss s = true ↔ ∃ j x, s.first.val ≤ j ∧ j ≤ s.last.val ∧ ss[j]? = some x ∧ owns x = true := by
  unfold maps
  rw [List.any_eq_true]
  constructor
  · rintro ⟨x,m,own⟩
    obtain ⟨i,is⟩ := List.mem_iff_getElem?.mp m
    rw [List.getElem?_drop,List.getElem?_take] at is
    split at is
    · exact ⟨_,x,Nat.le_add_right _ _,by omega,is,own⟩
    · simp at is
  · rintro ⟨j,x,lo,hi,is,own⟩
    refine ⟨x,List.mem_iff_getElem?.mpr ⟨j - s.first.val,?_⟩,own⟩
    rw [List.getElem?_drop,List.getElem?_take,ite_eq_left (by omega),Nat.add_sub_cancel' lo]
    exact is

theorem payload (outsecs : Slice Section) (order : Slice Id) (ss : List Section) (o : Ordered outsecs order ss) (s : Segment)
    (inside : s.last.val < ss.length) : has_load_payload s outsecs order = ok (maps ss s) := by
  obtain ⟨_,_,_,tl,_,_,_⟩ := consts
  have fits := o.fits
  unfold has_load_payload has_load_payload_loop
  suffices h : ∃ b, loop (has_load_payload_loop.body s.last outsecs order) s.first = ok b ∧ b = maps ss s by
    obtain ⟨b,run,rfl⟩ := h; exact run
  refine SectionLoads.run _ (s.last.val + 1)
    (fun n a => a.val = n ∧ s.first.val ≤ n ∧ ∀ j x, s.first.val ≤ j → j < n → ss[j]? = some x → owns x = false) (· = maps ss s) ?_
    s.first.val s.first ⟨rfl,le_refl _,fun j _ lo hi => absurd hi (by omega)⟩
  rintro n k ⟨rfl,lo,none_⟩
  unfold has_load_payload_loop.body
  by_cases le : k.val ≤ s.last.val
  swap
  · refine .inr ⟨false,?_,?_⟩
    · have : ¬ k ≤ s.last := by rw [UScalar.le_equiv]; exact le
      simp only [this,ite_false]
    · symm; rw [Bool.eq_false_iff]; intro t
      obtain ⟨j,x,p,q,is,own⟩ := (maps_iff ss s).mp t
      rw [none_ j x p (by omega) is] at own; exact absurd own (by simp)
  have le' : k ≤ s.last := by rw [UScalar.le_equiv]; exact le
  obtain ⟨x,at_⟩ : ∃ x, ss[k.val]? = some x := ⟨_,List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨id,i,f1,f2,f3⟩ := o.fetch k at_
  obtain ⟨k',u1,u2,u3⟩ := up k (by omega)
  simp only [le',ite_true,f1,f2,f3,nobits_exact,tl,bind_ok,lift,u1,u2]
  by_cases own : owns x = true
  · refine .inr ⟨true,?_,((maps_iff ss s).mpr ⟨_,x,lo,le,at_,own⟩).symm⟩
    unfold owns threadLocal at own
    by_cases z : x.size != 0#u64 <;> cases n : zeroFill x <;> by_cases t : x.flags &&& 1024#u64 != 0#u64 <;> simp_all
  · refine .inl ⟨k',?_,by omega,u3,by omega,fun j y p q is => ?_⟩
    · unfold owns threadLocal at own
      by_cases z : x.size != 0#u64 <;> cases n : zeroFill x <;> by_cases t : x.flags &&& 1024#u64 != 0#u64 <;> simp_all
    · by_cases e : j = k.val
      · subst e; rw [at_] at is; rw [← Option.some.inj is]; simpa using own
      · exact none_ j y p (by omega) is

/-- The count includes the first LOAD if the headers are in it, and every other LOAD that owns memory. -/
theorem counted (segments : Slice Segment) (outsecs : Slice Section) (order : Slice Id) (ss : List Section) (headers : Bool)
    (o : Ordered outsecs order ss) (inside : ∀ s ∈ segments.val, s.last.val < ss.length) :
    ∃ n, mapped_load_count segments outsecs order headers = ok n ∧
      n.val = segments.val.zipIdx.countP (fun p => (p.2 == 0 && headers) || maps ss p.1) := by
  have fits := segments.property
  unfold mapped_load_count mapped_load_count_loop
  refine SectionLoads.run _ segments.val.length
    (fun n a => a.2.val = n ∧ n ≤ segments.val.length ∧
      a.1.val = (segments.val.take n).zipIdx.countP (fun p => (p.2 == 0 && headers) || maps ss p.1)) _ ?_ 0 _ ⟨rfl,Nat.zero_le _,rfl⟩
  rintro n ⟨c,k⟩ ⟨rfl,le,cv⟩
  replace le : k.val ≤ segments.val.length := le
  simp only at cv ⊢
  have len : (Slice.len segments).val = segments.val.length := by simp
  unfold mapped_load_count_loop.body
  by_cases lt : k.val < segments.val.length
  swap
  · refine .inr ⟨c,?_,?_⟩
    · have : ¬ k < Slice.len segments := by rw [UScalar.lt_equiv,len]; exact lt
      simp only [this,ite_false]
    · rw [cv,List.take_of_length_le (by omega)]
  have more : k < Slice.len segments := by rw [UScalar.lt_equiv,len]; exact lt
  obtain ⟨s,f,is⟩ := Straight.result (Slice.index_usize_spec segments k lt)
  have here : segments.val[k.val]? = some s := by rw [is]; exact List.getElem?_eq_getElem lt
  have pay := payload outsecs order ss o s (inside s (List.mem_of_getElem? here))
  have small : c.val ≤ k.val := by
    rw [cv]; refine Nat.le_trans List.countP_le_length ?_; simp
  obtain ⟨k',u1,u2,u3⟩ := up k (by omega)
  obtain ⟨c',c1,c2,c3⟩ := up c (by omega)
  have grow : (segments.val.take (k.val + 1)).zipIdx.countP (fun p => (p.2 == 0 && headers) || maps ss p.1) =
      c.val + if ((k.val == 0 && headers) || maps ss s) = true then 1 else 0 := by
    rw [List.take_add_one,here,Option.toList_some,List.zipIdx_append,List.countP_append,← cv]
    simp [List.zipIdx,Nat.min_eq_left le]
  left
  simp only [more,ite_true,f,pay,bind_ok,lift,u1,u2,c1,c2]
  by_cases z : k = 0#usize
  · have z' : k.val = 0 := by rw [z]; rfl
    have zero : (0#usize : Std.Usize).val = 0 := rfl
    cases headers <;> cases m : maps ss s <;> rw [m] at grow <;> simp only [z,z',ite_true,ite_false,Bool.false_eq_true,bind_ok] at grow ⊢
    · exact ⟨(c,k'),rfl,by omega,by simpa [z'] using u3,by omega,by simpa using grow.symm⟩
    all_goals exact ⟨(c',k'),rfl,by omega,by simpa [z'] using u3,by omega,by rw [c3]; simpa using grow.symm⟩
  · have z' : k.val ≠ 0 := fun e => z (UScalar.eq_of_val_eq e)
    cases m : maps ss s <;> rw [m] at grow <;> simp only [z,ite_true,ite_false,Bool.false_eq_true,bind_ok]
    · exact ⟨(c,k'),rfl,lt,u3,lt,by simpa [z'] using grow.symm⟩
    · exact ⟨(c',k'),rfl,lt,u3,lt,by rw [c3]; simpa [z'] using grow.symm⟩

/-! ## Dropping empty LOADs -/

/-- The LOAD holds the ELF and program headers, or a section owns memory in it. -/
def kept (ss : List Section) (headers : Std.U64) (s : Segment) : Bool :=
  (s.offset = 0#u64 && s.filesz ≥ headers) || maps ss s

/-- Where the file ends so far. A LOAD without file bytes does not count. -/
def reach (n : Nat) (s : Segment) : Nat := if s.filesz.val = 0 then n else max n (s.offset.val + s.filesz.val)

theorem swapped {T : Type} (s : Slice T) (a b : Std.Usize) {x y : T} (ha : s.val[a.val]? = some x) (hb : s.val[b.val]? = some y) :
    ∃ t, core.slice.Slice.swap s a b = ok t ∧ t.val = (s.val.set a.val y).set b.val x := by
  obtain ⟨la,ia⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨lb,ib⟩ := List.getElem?_eq_some_iff.mp hb
  obtain ⟨u,ru,eu⟩ := Straight.result (Slice.index_usize_spec s a la)
  obtain ⟨v,rv,ev⟩ := Straight.result (Slice.index_usize_spec s b lb)
  obtain ⟨p,rp,ep⟩ := Straight.result (Slice.update_spec s a v la)
  obtain ⟨q,rq,eq⟩ := Straight.result (Slice.update_spec p b u (by rw [ep]; simpa using lb))
  refine ⟨q,?_,?_⟩
  · unfold core.slice.Slice.swap; simp [ru,rv,rp,rq]
  · rw [eq,ep,eu,ev,ia,ib]; simp

/-- Exactly the LOADs that map something stay, in order, and the file ends with the last byte of one of them. -/
theorem pruned (segments : alloc.vec.Vec Segment) (outsecs : Slice Section) (order : Slice Id) (ss : List Section) (off headers : Std.U64)
    (o : Ordered outsecs order ss) (inside : ∀ s ∈ segments.val, s.last.val < ss.length)
    (room : ∀ s ∈ segments.val, s.offset.val + s.filesz.val ≤ Std.U64.max) :
    ∃ v e, omit_empty_loads segments outsecs order off headers = ok (v,e) ∧ v.val = segments.val.filter (kept ss headers) ∧
      e.val = min off.val ((segments.val.filter (kept ss headers)).foldl reach headers.val) := by
  have fits := segments.property
  have loop_ : ∃ r, omit_empty_loads_loop segments outsecs order headers headers 0#usize 0#usize = ok r ∧
      r.1.val.take r.2.2.val = segments.val.filter (kept ss headers) ∧
        r.2.1.val = (segments.val.filter (kept ss headers)).foldl reach headers.val := by
    unfold omit_empty_loads_loop
    refine SectionLoads.run _ segments.val.length
      (fun n a => a.2.2.2.val = n ∧ n ≤ segments.val.length ∧ a.2.2.1.val ≤ n ∧ a.1.val.length = segments.val.length ∧
        a.1.val.take a.2.2.1.val = (segments.val.take n).filter (kept ss headers) ∧ a.1.val.drop n = segments.val.drop n ∧
        a.2.1.val = ((segments.val.take n).filter (kept ss headers)).foldl reach headers.val) _ ?_ 0 _
      ⟨rfl,Nat.zero_le _,le_refl _,rfl,by simp,rfl,by simp⟩
    rintro n ⟨v,e,c,k⟩ ⟨rfl,le,below,same,front,back,ev⟩
    replace le : k.val ≤ segments.val.length := le
    simp only at below same front back ev ⊢
    have len : (alloc.vec.Vec.len v).val = segments.val.length := by simpa using same
    unfold omit_empty_loads_loop.body
    by_cases lt : k.val < segments.val.length
    swap
    · refine .inr ⟨(v,e,c),?_,?_,?_⟩
      · have : ¬ k < alloc.vec.Vec.len v := by rw [UScalar.lt_equiv,len]; exact lt
        simp only [this,ite_false]
      · rw [front,List.take_of_length_le (by omega)]
      · rw [ev,List.take_of_length_le (by omega)]
    left
    have more : k < alloc.vec.Vec.len v := by rw [UScalar.lt_equiv,len]; exact lt
    obtain ⟨s,here⟩ : ∃ s, segments.val[k.val]? = some s := ⟨_,List.getElem?_eq_getElem lt⟩
    have there : v.val[k.val]? = some s := by
      have := congrArg (·[0]?) back
      simpa [List.getElem?_drop,here] using this
    have member := List.mem_of_getElem? here
    have pay := payload outsecs order ss o s (inside s member)
    obtain ⟨k',u1,u2,u3⟩ := up k (by omega)
    obtain ⟨c',c1,c2,c3⟩ := up c (by omega)
    obtain ⟨z,z1,z2,z3⟩ := Straight.plus64 s.offset s.filesz (room s member)
    obtain ⟨x,at_⟩ : ∃ x, v.val[c.val]? = some x := ⟨_,List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨t,sw,tv⟩ := swapped v.slice c k at_ there
    have next : (segments.val.take (k.val + 1)).filter (kept ss headers) =
        (segments.val.take k.val).filter (kept ss headers) ++ if kept ss headers s = true then [s] else [] := by
      rw [List.take_add_one,here,Option.toList_some,List.filter_append]
      simp [List.filter_cons]
    have rest : v.val.drop (k.val + 1) = segments.val.drop (k.val + 1) := by
      rw [← List.drop_drop,← List.drop_drop,back]
    have far : (if (s.filesz != 0#u64) = true then ok (core.cmp.impls.OrdU64.max e z) else ok e : Result Std.U64) =
        ok (if (s.filesz != 0#u64) = true then core.cmp.impls.OrdU64.max e z else e) := by split <;> rfl
    have ended : (if (s.filesz != 0#u64) = true then core.cmp.impls.OrdU64.max e z else e).val = reach e.val s := by
      unfold reach
      by_cases f : s.filesz = 0#u64
      · simp [f]
      · have : s.filesz.val ≠ 0 := fun h => f (UScalar.eq_of_val_eq h)
        simp only [bne_iff_ne,ne_eq,f,not_false_eq_true,ite_true,this,ite_false]
        rw [← z3]; exact core.cmp.impls.OrdU64.max_val ..
    have moved : ∀ w : alloc.vec.Vec Segment, w = ⟨t⟩ → kept ss headers s = true →
        w.val.length = segments.val.length ∧ w.val.take c'.val = (segments.val.take (k.val + 1)).filter (kept ss headers) ∧
          w.val.drop (k.val + 1) = segments.val.drop (k.val + 1) := by
      rintro _ rfl yes
      have wv : (⟨t⟩ : alloc.vec.Vec Segment).val = (v.val.set c.val s).set k.val x := tv
      have spot : ((v.val.set c.val s).set k.val x)[c.val]? = some s := by
        by_cases h : c.val = k.val
        · rw [h] at at_ ⊢
          rw [there] at at_
          rw [List.getElem?_set_self (by simpa using by omega),← Option.some.inj at_]
        · rw [List.getElem?_set_ne (Ne.symm h),List.getElem?_set_self (by omega)]
      refine ⟨by rw [wv]; simpa using same,?_,?_⟩
      · rw [wv,c3,List.take_add_one,spot,next,ite_eq_left yes,← front,List.take_set_of_le (by omega),List.take_set_of_le (by omega)]
        rfl
      · rw [wv,List.drop_set_of_lt (by omega),List.drop_set_of_lt (by omega),rest]
    simp only [more,ite_true,read there,pay,alloc.vec.Vec.deref_mut,bind_ok,lift,u1,u2,c1,c2,z1,z2,sw,far]
    by_cases yes : kept ss headers s = true
    · obtain ⟨m1,m2,m3⟩ := moved _ rfl yes
      refine ⟨(⟨t⟩,if (s.filesz != 0#u64) = true then core.cmp.impls.OrdU64.max e z else e,c',k'),?_,lt,u3,lt,by change c'.val ≤ k.val + 1; omega,m1,m2,m3,?_⟩
      · unfold kept at yes
        by_cases a : s.offset = 0#u64 <;> by_cases b : s.filesz ≥ headers <;> cases m : maps ss s <;> simp_all
      · simp only [next,ite_eq_left yes,List.foldl_append,← ev]; exact ended
    · refine ⟨(v,e,c,k'),?_,lt,u3,lt,by change c.val ≤ k.val + 1; omega,same,?_,rest,?_⟩
      · unfold kept at yes
        by_cases a : s.offset = 0#u64 <;> by_cases b : s.filesz ≥ headers <;> cases m : maps ss s <;> simp_all
        split
        · omega
        · simp
      · simp only [next,ite_eq_right yes,List.append_nil]; exact front
      · simp only [next,ite_eq_right yes,List.append_nil]; exact ev
  obtain ⟨⟨v,e,c⟩,run,front,ev⟩ := loop_
  obtain ⟨w,cut,wv⟩ := Straight.result (alloc.vec.Vec.truncate_spec v c)
  refine ⟨w,core.cmp.impls.OrdU64.min off e,?_,wv.trans front,?_⟩
  · unfold omit_empty_loads; simp [run,cut,lift]
  · rw [core.cmp.impls.OrdU64.min_val,ev]

#print axioms payload
#print axioms counted
#print axioms pruned

end LoadCounts
