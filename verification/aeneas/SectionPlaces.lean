import SectionLoads

/-! Section header numbers, and the final check that no two sections overlap in memory. -/
open Aeneas Aeneas.Std Result
namespace SectionPlaces
open bald_layout_segments SectionLoads
set_option linter.unusedSimpArgs false

/-! ## Header numbers -/

def number (id : Id) : Nat := UScalar.val (ty := .U32) id

/-- A section's number is its position plus one, as the table starts with an empty header. A section without a header gets zero. -/
theorem numbered (count : Std.Usize) (order : Slice Id) (inside : ∀ id ∈ order.val, number id < count.val)
    (once : (order.val.map number).Nodup) (small : order.val.length ≤ Std.U32.max) :
    ∃ v, own_indices count order = ok v ∧ v.val.length = count.val ∧
      (∀ (j : Nat) id, order.val[j]? = some id → ∃ x, v.val[number id]? = some x ∧ x.val = j + 1) ∧
      ∀ i < count.val, (∀ id ∈ order.val, number id ≠ i) → v.val[i]? = some 0#u32 := by
  have fits := order.property
  obtain ⟨z,made,zv,_⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneU32 0#u32 count rfl)
  have zv : z.val = List.replicate count.val 0#u32 := zv
  unfold own_indices own_indices_loop
  simp only [made,bind_ok]
  have goal := SectionLoads.run (fun (p : alloc.vec.Vec Std.U32 × Std.Usize) => own_indices_loop.body order p.1 p.2) order.val.length
    (fun n a => a.2.val = n ∧ n ≤ order.val.length ∧ a.1.val.length = count.val ∧
      (∀ j < n, ∀ id, order.val[j]? = some id → ∃ x, a.1.val[number id]? = some x ∧ x.val = j + 1) ∧
      ∀ i < count.val, (∀ j < n, ∀ id, order.val[j]? = some id → number id ≠ i) → a.1.val[i]? = some 0#u32)
    (fun v => v.val.length = count.val ∧
      (∀ (j : Nat) id, order.val[j]? = some id → ∃ x, v.val[number id]? = some x ∧ x.val = j + 1) ∧
      ∀ i < count.val, (∀ id ∈ order.val, number id ≠ i) → v.val[i]? = some 0#u32) ?_ 0 (z,0#usize)
    ⟨rfl,Nat.zero_le _,by simp [zv],fun j lt => absurd lt (by omega),fun i lt _ => by simp [zv,lt]⟩
  · exact goal
  rintro n ⟨v,k⟩ ⟨rfl,le,same,done_,none_⟩
  replace le : k.val ≤ order.val.length := le
  simp only at same done_ none_ ⊢
  have len : (Slice.len order).val = order.val.length := by simp
  unfold own_indices_loop.body
  by_cases lt : k.val < order.val.length
  swap
  · refine .inr ⟨v,?_,same,fun j id is => ?_,fun i lt' no => none_ i lt' fun j _ id is => no id (List.mem_of_getElem? is)⟩
    · have : ¬ k < Slice.len order := by rw [UScalar.lt_equiv,len]; exact lt
      simp only [this,ite_false]
    · exact done_ j (by have := (List.getElem?_eq_some_iff.mp is).1; omega) id is
  left
  have more : k < Slice.len order := by rw [UScalar.lt_equiv,len]; exact lt
  obtain ⟨id,f,is⟩ := Straight.result (Slice.index_usize_spec order k lt)
  have here : order.val[k.val]? = some id := by rw [is]; exact List.getElem?_eq_getElem lt
  have room := inside id (List.mem_of_getElem? here)
  obtain ⟨k',u1,u2,u3⟩ := up k (by omega)
  obtain ⟨r,t1,t2,_⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec k')
  obtain ⟨x,rfl,xv⟩ := t2 (by omega)
  have wide : (UScalar.cast .Usize (id : Std.U32)).val = number id := by simp [number]
  obtain ⟨y,there⟩ : ∃ y, v.val[(UScalar.cast .Usize (id : Std.U32)).val]? = some y :=
    ⟨_,List.getElem?_eq_getElem (by rw [wide,same]; exact room)⟩
  have after : (v.set (UScalar.cast .Usize (id : Std.U32)) x).val = v.val.set (number id) x := by simp [number]
  refine ⟨(v.set (UScalar.cast .Usize (id : Std.U32)) x,k'),?_,lt,u3,lt,?_,?_,?_⟩
  · simp only [more,ite_true,u1,u2,t1,f,bald_layout_merge_types.OutputSectionId.index,edit there,lift,bind_ok,
      core.result.Result.unwrap_or]
    simp
  · simpa [after] using same
  · intro j b other at_
    simp only [after]
    by_cases e : j = k.val
    · subst e; rw [here] at at_; obtain rfl := Option.some.inj at_
      exact ⟨x,by rw [List.getElem?_set_self (by omega)],by omega⟩
    · obtain ⟨w,old,wv⟩ := done_ j (by omega) other at_
      refine ⟨w,?_,wv⟩
      rw [List.getElem?_set_ne ?_]
      · exact old
      · intro clash
        have a := congrArg (Option.map number) here
        have b := congrArg (Option.map number) at_
        rw [← List.getElem?_map] at a b
        simp only [Option.map_some,clash] at a b
        exact e (((List.Nodup.getElem?_inj (by simpa using lt) once).mp (a.trans b.symm)).symm)
  · intro i b no
    simp only [after]
    rw [List.getElem?_set_ne (no k.val (by omega) id here)]
    exact none_ i b fun j c => no j (by omega)

/-! ## Overlaps -/

def stop (s : Section) : Nat := s.addr.val + s.size.val

/-- The scan finds the first section, from `start` on, that begins inside the one before it. -/
theorem scanned (outsecs : Slice Section) (placed : Slice Id) (ss : List Section) (start : Std.Usize) (o : Ordered outsecs placed ss)
    (positive : 0 < start.val) (sorted : ss.Pairwise (fun a b => a.addr.val ≤ b.addr.val)) :
    ∃ r, next_overlap outsecs placed start = ok r ∧ ∃ n, start.val ≤ n ∧
      (∀ j a b, start.val ≤ j → j < n → ss[j - 1]? = some a → ss[j]? = some b → stop a ≤ b.addr.val) ∧
      match r with
      | none => ss.length ≤ n
      | some i => i.val = n ∧ ∃ a b, ss[n - 1]? = some a ∧ ss[n]? = some b ∧ b.addr.val < stop a := by
  have fits := o.fits
  unfold next_overlap next_overlap_loop
  refine SectionLoads.run _ ss.length
    (fun n a => a.val = n ∧ start.val ≤ n ∧
      ∀ j a b, start.val ≤ j → j < n → ss[j - 1]? = some a → ss[j]? = some b → stop a ≤ b.addr.val) _ ?_ start.val _
    ⟨rfl,le_refl _,fun j _ _ lo hi => absurd hi (by omega)⟩
  rintro n k ⟨rfl,lo,clear⟩
  have len : (Slice.len placed).val = ss.length := by simpa using o.length
  unfold next_overlap_loop.body
  by_cases lt : k.val < ss.length
  swap
  · refine .inr ⟨none,?_,k.val,lo,clear,by omega⟩
    have : ¬ k < Slice.len placed := by rw [UScalar.lt_equiv,len]; exact lt
    simp only [this,ite_false]
  have more : k < Slice.len placed := by rw [UScalar.lt_equiv,len]; exact lt
  obtain ⟨p,p1,p2,p3⟩ := Straight.minusSize k 1#usize (by change 1 ≤ k.val; omega)
  replace p3 : p.val = k.val - 1 := p3
  obtain ⟨b,hb⟩ : ∃ b, ss[k.val]? = some b := ⟨_,List.getElem?_eq_getElem lt⟩
  obtain ⟨a,ha⟩ : ∃ a, ss[p.val]? = some a := ⟨_,List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨i₁,j₁,f1,f2,f3⟩ := o.fetch k hb
  obtain ⟨i₂,j₂,g1,g2,g3⟩ := o.fetch p ha
  obtain ⟨la,ea⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨lb,eb⟩ := List.getElem?_eq_some_iff.mp hb
  have rise : a.addr.val ≤ b.addr.val := by
    have := List.pairwise_iff_getElem.mp sorted p.val k.val la lb (by omega)
    rwa [ea,eb] at this
  obtain ⟨d,d1,d2,d3⟩ := Straight.minus64 b.addr a.addr rise
  obtain ⟨k',u1,u2,u3⟩ := up k (by omega)
  simp only [more,ite_true,p1,p2,f1,f2,f3,g1,g2,g3,d1,d2,u1,u2,bind_ok,lift]
  rw [p3] at ha
  by_cases over : a.size > d
  · refine .inr ⟨some k,by simp only [over,ite_true],k.val,lo,clear,rfl,a,b,ha,hb,?_⟩
    have : d.val < a.size.val := over
    unfold stop; omega
  · refine .inl ⟨k',by simp only [over,ite_false],lt,u3,by omega,fun j x y l h hx hy => ?_⟩
    by_cases e : j = k.val
    · subst e; rw [ha] at hx; rw [hb] at hy
      obtain rfl := Option.some.inj hx; obtain rfl := Option.some.inj hy
      have : ¬ d.val < a.size.val := over
      unfold stop; omega
    · exact clear j x y l (by omega) hx hy

/-- If the whole scan finds nothing, no two sections share an address. -/
theorem disjoint (outsecs : Slice Section) (placed : Slice Id) (ss : List Section) (o : Ordered outsecs placed ss)
    (sorted : ss.Pairwise (fun a b => a.addr.val ≤ b.addr.val)) (clear : next_overlap outsecs placed 1#usize = ok none) :
    ss.Pairwise (fun a b => stop a ≤ b.addr.val) := by
  obtain ⟨r,run,n,lo,far,ends⟩ := scanned outsecs placed ss 1#usize o (by decide) sorted
  rw [clear] at run
  obtain rfl : none = r := by simpa using run
  replace ends : ss.length ≤ n := ends
  rw [List.pairwise_iff_getElem] at sorted ⊢
  intro i j hi hj lt
  have near := far (i + 1) ss[i] (ss[i + 1]'(by omega)) (by change 1 ≤ i + 1; omega) (by omega)
    (by simp) (List.getElem?_eq_getElem _)
  by_cases e : j = i + 1
  · subst e; exact near
  · exact Nat.le_trans near (sorted (i + 1) j (by omega) hj (by omega))

/-! ## Execute-only code -/

/-- Code becomes execute-only unless the ELF headers, which the loader reads, are in the same LOAD. -/
def hidden (headers : Std.U64) (s : Segment) : Segment :=
  if s.flags = 4#u32 ||| 1#u32 ∧ ¬ (s.offset = 0#u64 ∧ s.filesz ≥ headers) then {s with flags := 1#u32} else s

theorem flagged (headers : Std.U64) (s : Segment) :
    (if s.flags = 4#u32 ||| 1#u32 then
      if s.offset = 0#u64 then if s.filesz ≥ headers then ok s.flags else ok 1#u32 else ok 1#u32
    else ok s.flags : Result Std.U32) = ok (hidden headers s).flags := by
  unfold hidden
  split
  · split
    · split <;> simp_all
    · simp_all
  · simp_all

theorem only_flags (headers : Std.U64) (s : Segment) : {s with flags := (hidden headers s).flags} = hidden headers s := by
  unfold hidden; split <;> rfl

theorem code_only (segments : Slice Segment) (headers : Std.U64) :
    ∃ v, execute_only segments headers = ok v ∧ v.val = segments.val.map (hidden headers) := by
  obtain ⟨_,_,_,_,r',_,x'⟩ := consts
  have fits := segments.property
  unfold execute_only execute_only_loop
  refine SectionLoads.run _ segments.val.length
    (fun n a => a.2.val = n ∧ n ≤ segments.val.length ∧
      a.1.val = (segments.val.take n).map (hidden headers) ++ segments.val.drop n) _ ?_ 0 _ ⟨rfl,Nat.zero_le _,by simp⟩
  rintro n ⟨v,k⟩ ⟨rfl,le,vv⟩
  replace le : k.val ≤ segments.val.length := le
  simp only at vv ⊢
  have len : (Slice.len v).val = segments.val.length := by simp [vv]; omega
  unfold execute_only_loop.body
  by_cases lt : k.val < segments.val.length
  swap
  · refine .inr ⟨v,?_,?_⟩
    · have : ¬ k < Slice.len v := by rw [UScalar.lt_equiv,len]; exact lt
      simp only [this,ite_false]
    · rw [vv,List.take_of_length_le (by omega),List.drop_of_length_le (by omega),List.append_nil]
  left
  have more : k < Slice.len v := by rw [UScalar.lt_equiv,len]; exact lt
  have lt' : k.val < v.val.length := by simpa using (len ▸ lt : k.val < (Slice.len v).val)
  obtain ⟨⟨s,back⟩,f,is,rfl⟩ := Straight.result (Slice.index_mut_usize_spec v k lt')
  have here : segments.val[k.val]? = some s := by
    have : v.val[k.val]? = some s := by rw [is]; exact List.getElem?_eq_getElem lt'
    rw [vv,List.getElem?_append_right (by simp)] at this
    simpa [Nat.min_eq_left le] using this
  obtain ⟨k',u1,u2,u3⟩ := up k (by omega)
  refine ⟨(v.set k (hidden headers s),k'),?_,lt,u3,lt,?_⟩
  · simp only [more,ite_true,f,r',x',bind_ok,lift,u1,u2]
    rw [← only_flags headers s]
    exact (Straight.pass (flagged headers s) _).trans rfl
  · have : v.val.set k.val (hidden headers s) = (segments.val.take (k.val + 1)).map (hidden headers) ++ segments.val.drop (k.val + 1) := by
      obtain ⟨_,e⟩ := List.getElem?_eq_some_iff.mp here
      rw [vv,List.take_add_one,here,List.drop_eq_getElem_cons lt,e]
      simp [List.set_append,Nat.min_eq_left le]
    simpa using this

#print axioms numbered
#print axioms scanned
#print axioms disjoint
#print axioms code_only

end SectionPlaces
