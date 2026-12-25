import LayoutSegmentNumbers
import LoopRun

/-! **Positions after empty sections leave the order.** Segments and groups of notes name their first and last section by its position in the
order. `drop_empty` leaves sections out of it, and `renumber_segments` and `renumber_notes` give the new positions of the same sections. -/
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
namespace SegmentNumbers
open bald_layout_segment_numbers
abbrev Id := bald_layout_merge_types.OutputSectionId
abbrev Segment := bald_layout_placement.Segment

/-- The sections of a segment. -/
def held (order : List Id) (s : Segment) : List Id := (order.drop s.first.val).take (s.last.val + 1 - s.first.val)

/-- The segment has the kept ones of its sections, and nothing else changed. A segment that had none stays as it was. -/
structure Kept (keep : Id → Bool) (before after : List Id) (s t : Segment) : Prop where
  same : t = { s with first := t.first, last := t.last }
  holds : s.first.val ≤ s.last.val → s.last.val < before.length → held after t = (held before s).filter keep
  bare : ¬(s.first.val ≤ s.last.val ∧ s.last.val < before.length) → t = s

private theorem retained {T F : Type} (inst : core.ops.function.FnMut F T Bool) (f : F) (p : T → Bool) : ∀ xs : List T,
    (∀ x ∈ xs, inst.call_mut f x = ok (p x,f)) → alloc.vec.retainList inst f xs = ok (xs.filter p)
  | [], _ => rfl
  | x :: xs, h => by
    rw [alloc.vec.retainList,h x List.mem_cons_self]
    have rest := retained inst f p xs fun y my => h y (List.mem_cons_of_mem _ my)
    cases e : p x <;> simp [rest,e]

/-- **What leaves the order.** Only sections without bytes go, and those that stay keep their order. `total` says that the test for the others returns. -/
theorem emptied {F : Type} (inst : core.ops.function.Fn F Id Bool) (kept : F) (total : ∀ id, ∃ b, inst.call kept id = ok b)
    (outsecs : Slice bald_layout_merge_types.OutputSection) (order : alloc.vec.Vec Id)
    (valid : ∀ id ∈ order.val, ∃ s, outsecs.val[(UScalar.cast .Usize id : Std.Usize).val]? = some s) :
    ∃ (out : alloc.vec.Vec Id) (keep : Id → Bool), drop_empty inst outsecs order kept = ok out ∧ out.val = order.val.filter keep ∧
      ∀ id ∈ order.val, keep id = false → ∃ s, outsecs.val[(UScalar.cast .Usize id : Std.Usize).val]? = some s ∧ s.size.val = 0 := by
  choose K hK using total
  let keep (id : Id) : Bool := match outsecs.val[(UScalar.cast .Usize id : Std.Usize).val]? with
    | some s => decide (s.size ≠ 0#u64) || K id
    | none => true
  have small : (order.val.filter keep).length ≤ Std.Usize.max := (List.length_filter_le _ _).trans order.property
  refine ⟨.from (order.val.filter keep) small,keep,?_,by simp,fun id mem gone => ?_⟩
  · have run := retained (drop_empty.closure.Insts.CoreOpsFunctionFnMutTupleShared4OutputSectionIdBool inst) (outsecs,kept) keep order.val
      fun id mem => ?_
    · unfold drop_empty alloc.vec.Vec.retain
      refine (Straight.pass run _).trans ?_
      rw [dite_eq_left small]
    · obtain ⟨s,h⟩ := valid id mem
      have is : keep id = (decide (s.size ≠ 0#u64) || K id) := by simp only [keep,h]
      rw [is]
      refine (Straight.pass (rfl : bald_layout_merge_types.OutputSectionId.index id = ok _) _).trans ?_
      refine (Straight.pass (LoopRun.peek h) _).trans ?_
      by_cases z : s.size = 0#u64
      · refine (ite_eq_right (by simp [z])).trans ((Straight.pass (hK id) _).trans ?_)
        simp [z]
      · refine (ite_eq_left (bne_iff_ne.mpr z)).trans ?_
        simp [z]
  · obtain ⟨s,h⟩ := valid id mem
    have is : keep id = (decide (s.size ≠ 0#u64) || K id) := by simp only [keep,h]
    rw [is] at gone
    exact ⟨s,h,by simp at gone; exact gone.1⟩

private theorem number_ (a b : Id) : UScalar.cast .Usize a = UScalar.cast .Usize b ↔ a = b := by
  refine ⟨fun h => ?_,fun h => by rw [h]⟩
  have val (x : Std.U32) : (UScalar.cast .Usize x).val = x.val := by
    rw [UScalar.cast_val_eq]
    have := x.hBounds
    refine Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le this ?_)
    exact Nat.pow_le_pow_right (by omega) (by cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits])
  have := congrArg UScalar.val h
  rw [val,val] at this
  exact UScalar.eq_of_val_eq this

/-- How many of the first `k` sections stay. -/
def place (keep : Id → Bool) (before : List Id) (k : Nat) : Nat := ((before.take k).filter keep).length

private theorem split_ (keep : Id → Bool) (before : List Id) (k : Nat) :
    before.filter keep = (before.take k).filter keep ++ (before.drop k).filter keep := by
  rw [← List.filter_append,List.take_append_drop]

private theorem next_ {keep : Id → Bool} {before : List Id} {k : Nat} {x : Id} (h : before[k]? = some x) :
    place keep before (k + 1) = place keep before k + if keep x then 1 else 0 := by
  unfold place
  rw [List.take_add_one,h,List.filter_append,List.length_append]
  cases e : keep x <;> simp [e]

private theorem there_ {keep : Id → Bool} {before : List Id} (nodup : before.Nodup) {k : Nat} {x : Id} (h : before[k]? = some x) :
    (before.filter keep)[place keep before k]? = some x ↔ keep x = true := by
  obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp h
  have e : before.drop k = x :: before.drop (k + 1) := by rw [List.drop_eq_getElem_cons lt,is]
  unfold place
  rw [split_ keep before k,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,e]
  constructor
  · intro f
    by_contra no
    rw [List.filter_cons_of_neg no] at f
    have mem := (List.mem_filter.mp (List.mem_of_getElem? f)).1
    have d : (before.drop k).Nodup := nodup.sublist (List.drop_sublist _ _)
    rw [e] at d
    exact (List.nodup_cons.mp d).1 mem
  · intro yes
    rw [List.filter_cons_of_pos yes]; rfl

private theorem numbers (keep : Id → Bool) (before order : Slice Id) (nodup : before.val.Nodup) (is : order.val = before.val.filter keep)
    (small : before.val.length < Std.Usize.max) :
    ∃ v, kept_before before order = ok v ∧ ∀ k ≤ before.val.length, ∃ x, v.val[k]? = some x ∧ x.val = place keep before.val k := by
  have run := LoopRun.run (fun a => kept_before_loop.body before order a.1 a.2.1 a.2.2) before.val.length
    (fun k a => a.2.2.val = k ∧ k ≤ before.val.length ∧ a.2.1.val = place keep before.val k ∧ a.1.val.length = k ∧
      ∀ j < k, ∃ x, a.1.val[j]? = some x ∧ x.val = place keep before.val j)
    (fun r => r.2.val = place keep before.val before.val.length ∧ r.1.val.length = before.val.length ∧
      ∀ j < before.val.length, ∃ x, r.1.val[j]? = some x ∧ x.val = place keep before.val j) ?_ 0
    (alloc.vec.Vec.with_capacity Std.Usize 0#usize,0#usize,0#usize) ⟨rfl,Nat.zero_le _,rfl,rfl,by omega⟩
  · obtain ⟨⟨kept,count⟩,go,c,len,all_⟩ := run
    dsimp only at c len all_
    obtain ⟨n,n1,n1',-⟩ := LoopRun.up (Slice.len before) (by simp only [Slice.len_val]; have : before.length = before.val.length := rfl; omega)
    obtain ⟨w,w1,w2⟩ := Straight.result (alloc.vec.Vec.push_spec kept count (by rw [len]; exact small))
    refine ⟨w,?_,fun k le => ?_⟩
    · unfold kept_before
      simp only [n1,n1',lift,bind_ok]
      rw [show kept_before_loop before order (alloc.vec.Vec.with_capacity Std.Usize n) 0#usize 0#usize = ok (kept,count) from go]
      simp only [bind_ok]
      exact w1
    · rw [w2]
      rcases Nat.lt_or_eq_of_le le with lt | rfl
      · obtain ⟨x,f,e⟩ := all_ k lt
        exact ⟨x,by rw [List.getElem?_append_left (by omega)]; exact f,e⟩
      · exact ⟨count,by rw [← len]; simp,c⟩
  · rintro k ⟨kept,count,index⟩ ⟨rfl,le,c,len,all_⟩
    dsimp only at le c len all_ ⊢
    unfold kept_before_loop.body
    by_cases lt : index.val < before.val.length
    · refine .inl ?_
      obtain ⟨v,v1,v2⟩ := Straight.result (alloc.vec.Vec.push_spec kept count (by rw [len]; omega))
      obtain ⟨j,j1,j1',j2⟩ := LoopRun.up index (by omega)
      have h : before.val[index.val]? = some before.val[index.val] := List.getElem?_eq_getElem lt
      have there := there_ (keep := keep) nodup h
      rw [← is,← c] at there
      have more := next_ (keep := keep) h
      have most : place keep before.val index.val ≤ index.val := by
        unfold place; exact (List.length_filter_le _ _).trans (by rw [List.length_take]; omega)
      obtain ⟨c',c1,c1',c2⟩ := LoopRun.up count (by omega)
      refine ⟨(v,if keep before.val[index.val] then c' else count,j),?_,lt,j2,lt,?_,?_,?_⟩
      · rw [ite_eq_left (by simpa using lt)]
        simp only [v1,bind_ok]
        by_cases inside : count.val < order.val.length
        · have g : order.val[count.val]? = some order.val[count.val] := List.getElem?_eq_getElem inside
          rw [ite_eq_left (by simpa using inside),LoopRun.peek g,LoopRun.peek h]
          simp only [bind_ok,bald_layout_merge_types.OutputSectionId.index,number_]
          rw [g,Option.some_inj] at there
          by_cases yes : keep before.val[index.val] = true
          · rw [ite_eq_left (there.mpr yes),ite_eq_left yes]
            simp only [c1,c1',j1,j1',lift,bind_ok]
          · rw [ite_eq_right (fun e => yes (there.mp e)),ite_eq_right yes]
            simp only [j1,j1',lift,bind_ok]
        · rw [ite_eq_right (by simpa using inside)]
          have no : ¬keep before.val[index.val] = true := fun yes => by
            have := (List.getElem?_eq_some_iff.mp (there.mpr yes)).1
            exact inside this
          rw [ite_eq_right no]
          simp only [j1,j1',lift,bind_ok]
      · rw [more]; dsimp only; split <;> omega
      · dsimp only; rw [v2,List.length_append,len]; rfl
      · intro i less
        dsimp only
        rw [v2]
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ less) with l | rfl
        · obtain ⟨x,f,e⟩ := all_ i l
          exact ⟨x,by rw [List.getElem?_append_left (by omega)]; exact f,e⟩
        · exact ⟨count,by rw [← len]; simp,c⟩
    · have e : index.val = before.val.length := by omega
      exact .inr ⟨(kept,count),by rw [ite_eq_right (by simpa using lt)],by rw [← e]; exact c,by rw [← e]; exact len,by rw [← e]; exact all_⟩

/-- The kept sections of a range are a range of the kept sections. -/
private theorem range_ (keep : Id → Bool) (before : List Id) {a b : Nat} (le : a ≤ b) :
    ((before.filter keep).drop (place keep before a)).take (place keep before b - place keep before a) = ((before.drop a).take (b - a)).filter keep := by
  have cut : before.take b = before.take a ++ (before.drop a).take (b - a) := by
    rw [← List.take_add]; congr 1; omega
  have len : place keep before b - place keep before a = (((before.drop a).take (b - a)).filter keep).length := by
    unfold place; rw [cut,List.filter_append,List.length_append]; omega
  rw [split_ keep before a,show place keep before a = ((before.take a).filter keep).length from rfl,List.drop_left]
  have rest : (before.drop a).filter keep = ((before.drop a).take (b - a)).filter keep ++ ((before.drop a).drop (b - a)).filter keep := by
    rw [← List.filter_append,List.take_append_drop]
  rw [show ((before.take a).filter keep).length = place keep before a from rfl,len,rest]
  exact List.take_left

private theorem grows (keep : Id → Bool) (before : List Id) {a b : Nat} (le : a ≤ b) : place keep before a ≤ place keep before b := by
  unfold place
  exact ((List.take_sublist_take_left le).filter _).length_le

/-- `renumber_segments`: every segment holds the kept ones of its sections, and nothing else about it changes. -/
theorem segments_kept (keep : Id → Bool) (segments : Slice Segment) (before order : Slice Id) (nodup : before.val.Nodup)
    (is : order.val = before.val.filter keep) (small : before.val.length < Std.Usize.max) :
    ∃ out, renumber_segments segments before order = ok out ∧ List.Forall₂ (Kept keep before.val order.val) segments.val out.val := by
  unfold renumber_segments
  by_cases same : before.val.length = order.val.length
  · refine ⟨segments,by rw [ite_eq_left (UScalar.eq_of_val_eq (by simpa using same))],?_⟩
    have all_ : ∀ x ∈ before.val, keep x = true := by
      rw [is] at same; exact List.length_filter_eq_length_iff.mp same.symm
    have e : order.val = before.val := by rw [is]; exact List.filter_eq_self.mpr all_
    refine List.forall₂_same.mpr fun s _ => ⟨rfl,fun _ _ => ?_,fun _ => rfl⟩
    rw [e]
    exact (List.filter_eq_self.mpr fun x mem => all_ x (List.mem_of_mem_drop (List.mem_of_mem_take mem))).symm
  · obtain ⟨kept,run,at_⟩ := numbers keep before order nodup is small
    rw [ite_eq_right (fun e => same (by simpa using congrArg UScalar.val e)),run]
    simp only [bind_ok]
    obtain ⟨out,go,len,all_⟩ := LoopRun.run (fun a => renumber_segments_loop.body before kept a.1 a.2) segments.val.length
      (fun k a => a.2.val = k ∧ k ≤ segments.val.length ∧ a.1.val.length = segments.val.length ∧
        (∀ j < k, ∀ s, segments.val[j]? = some s → ∃ t, a.1.val[j]? = some t ∧ Kept keep before.val order.val s t) ∧
        ∀ j, k ≤ j → a.1.val[j]? = segments.val[j]?)
      (fun r => r.val.length = segments.val.length ∧
        ∀ j s, segments.val[j]? = some s → ∃ t, r.val[j]? = some t ∧ Kept keep before.val order.val s t)
      (by
        rintro k ⟨segs,index⟩ ⟨rfl,le,len,done_,rest⟩
        dsimp only at le len done_ rest ⊢
        by_cases lt : index.val < segments.val.length
        · refine .inl ?_
          obtain ⟨j,j1,j1',j2⟩ := LoopRun.up index (by have := segments.property; omega)
          have h : segs.val[index.val]? = some segments.val[index.val] := by
            rw [rest index.val (Nat.le_refl _)]; exact List.getElem?_eq_getElem lt
          generalize segments.val[index.val] = s at h
          have orig : segments.val[index.val]? = some s := by rw [← rest index.val (Nat.le_refl _)]; exact h
          have close (p : Std.Usize × Std.Usize) (p2 : Kept keep before.val order.val s { s with first := p.1, last := p.2 }) :
              index.val < segments.val.length ∧ j.val = index.val + 1 ∧ index.val + 1 ≤ segments.val.length ∧
              (segs.set index { s with first := p.1, last := p.2 }).val.length = segments.val.length ∧
              (∀ i < index.val + 1, ∀ t, segments.val[i]? = some t →
                ∃ t', (segs.set index { s with first := p.1, last := p.2 }).val[i]? = some t' ∧ Kept keep before.val order.val t t') ∧
              ∀ i, index.val + 1 ≤ i → (segs.set index { s with first := p.1, last := p.2 }).val[i]? = segments.val[i]? := by
            refine ⟨lt,j2,lt,by simpa using len,fun i less t ht => ?_,fun i ge => ?_⟩
            · rw [Slice.set_val_eq]
              rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ less) with l | rfl
              · rw [List.getElem?_set_ne (by omega)]; exact done_ i l t ht
              · obtain rfl : s = t := by rw [orig] at ht; exact Option.some.inj ht
                exact ⟨_,List.getElem?_set_self (by omega),p2⟩
            · rw [Slice.set_val_eq,List.getElem?_set_ne (by omega)]; exact rest i (by omega)
          suffices ∃ p : Std.Usize × Std.Usize, Kept keep before.val order.val s { s with first := p.1, last := p.2 } ∧
              renumber_segments_loop.body before kept segs index = ok (.cont (segs.set index { s with first := p.1, last := p.2 },j)) by
            obtain ⟨p,p2,run⟩ := this
            exact ⟨_,run,close p p2⟩
          have go (p : Std.Usize × Std.Usize) : (index_ : Result Std.Usize) → index_ = ok j → (do
              let k ← index_
              ok (ControlFlow.cont (β := Slice Segment) (segs.set index { s with first := p.1, last := p.2 },k))) =
              ok (.cont (segs.set index { s with first := p.1, last := p.2 },j)) := fun _ h => by rw [h,bind_ok]
          have test : index < Slice.len segs := by simp only [UScalar.lt_equiv,Slice.len_val]; show index.val < segs.val.length; omega
          unfold renumber_segments_loop.body
          rw [ite_eq_left test,LoopRun.slot h]
          simp only [bind_ok]
          by_cases a : s.first.val ≤ s.last.val
          · by_cases b : s.last.val < before.val.length
            · obtain ⟨x,fx,ex⟩ := at_ s.first.val (by omega)
              obtain ⟨y,fy,ey⟩ := at_ (s.last.val + 1) b
              obtain ⟨n,n1,n1',n2⟩ := LoopRun.up s.last (by omega)
              have gx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) kept s.first = ok x := by
                rw [alloc.vec.Vec.index_slice_index]; exact LoopRun.peek fx
              have gy : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) kept n = ok y := by
                rw [alloc.vec.Vec.index_slice_index]; exact LoopRun.peek (by rw [n2]; exact fy)
              have R := range_ keep before.val (a := s.first.val) (b := s.last.val + 1) (by omega)
              have G := grows keep before.val (a := s.first.val) (b := s.last.val + 1) (by omega)
              rw [← is,← ex,← ey] at R
              by_cases more : x.val < y.val
              · obtain ⟨z,z1,z1',z2⟩ := Straight.minusSize y 1#usize (by show 1 ≤ y.val; omega)
                have z2 : z.val = y.val - 1 := z2
                refine ⟨(x,z),⟨rfl,fun _ _ => ?_,fun no => absurd ⟨a,b⟩ no⟩,(Straight.pass (x := (x,z)) ?_ _).trans ?_⟩
                · show (order.val.drop x.val).take (z.val + 1 - x.val) = _
                  rw [show z.val + 1 - x.val = y.val - x.val by omega,R]; rfl
                · rw [ite_eq_left (by simpa using a),ite_eq_left (by simpa using b)]
                  simp only [gx,n1,n1',lift,gy,bind_ok]
                  rw [ite_eq_left (by simpa using more)]
                  simp only [z1,z1',lift,bind_ok]
                · exact go (x,z) _ (by simp only [j1,j1',lift])
              · refine ⟨(1#usize,0#usize),⟨rfl,fun _ _ => ?_,fun no => absurd ⟨a,b⟩ no⟩,(Straight.pass (x := (1#usize,0#usize)) ?_ _).trans ?_⟩
                · rw [show y.val - x.val = 0 by omega,List.take_zero] at R
                  show (order.val.drop 1).take (0 + 1 - 1) = _
                  rw [show 0 + 1 - 1 = 0 from rfl,List.take_zero,R]; rfl
                · rw [ite_eq_left (by simpa using a),ite_eq_left (by simpa using b)]
                  simp only [gx,n1,n1',lift,gy,bind_ok]
                  rw [ite_eq_right (by simpa using more)]
                · exact go (1#usize,0#usize) _ (by simp only [j1,j1',lift])
            · refine ⟨(s.first,s.last),⟨rfl,fun _ h => absurd h b,fun _ => rfl⟩,(Straight.pass (x := (s.first,s.last)) ?_ _).trans ?_⟩
              · rw [ite_eq_left (by simpa using a),ite_eq_right (by simpa using b)]
              · exact go (s.first,s.last) _ (by simp only [j1,j1',lift])
          · refine ⟨(s.first,s.last),⟨rfl,fun h => absurd h a,fun _ => rfl⟩,(Straight.pass (x := (s.first,s.last)) ?_ _).trans ?_⟩
            · rw [ite_eq_right (by simpa using a)]
            · exact go (s.first,s.last) _ (by simp only [j1,j1',lift])
        · refine .inr ⟨segs,by unfold renumber_segments_loop.body; rw [ite_eq_right (by simp only [UScalar.lt_equiv,Slice.len_val]; show ¬index.val < segs.val.length; omega)],len,fun j s h => ?_⟩
          exact done_ j (by have := (List.getElem?_eq_some_iff.mp h).1; omega) s h)
      0 (segments,0#usize) ⟨rfl,Nat.zero_le _,rfl,by omega,fun _ _ => rfl⟩
    refine ⟨out,go,List.forall₂_iff_get.mpr ⟨len.symm,fun i h h' => ?_⟩⟩
    obtain ⟨t,f,k⟩ := all_ i _ (List.getElem?_eq_getElem h)
    have : out.val[i] = t := (List.getElem?_eq_some_iff.mp f).2
    simp only [List.get_eq_getElem]
    rw [this]; exact k

abbrev Group := Std.Usize × Std.Usize × Std.U64

/-- The same two sections at their places in another order. -/
structure Moved (before after : List Id) (g h : Group) : Prop where
  first : ∃ x, before[g.1.val]? = some x ∧ after[h.1.val]? = some x
  last : ∃ x, before[g.2.1.val]? = some x ∧ after[h.2.1.val]? = some x
  align : h.2.2 = g.2.2

private theorem position_ (x : Id) (order : Slice Id) (mem : x ∈ order.val) :
    ∃ i, position x order = ok (some i) ∧ order.val[i.val]? = some x := by
  obtain ⟨n,at_⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨b,go,i,rfl,f⟩ := LoopRun.run (position_loop.body x order) order.val.length
    (fun k a => a.val = k ∧ k ≤ n) (fun r => ∃ i, r = some i ∧ order.val[i.val]? = some x) (by
      rintro k index ⟨rfl,le⟩
      have lt := (List.getElem?_eq_some_iff.mp at_).1
      have h : order.val[index.val]? = some order.val[index.val] := List.getElem?_eq_getElem (by omega)
      unfold position_loop.body
      rw [ite_eq_left (by simp only [UScalar.lt_equiv,Slice.len_val]; show index.val < order.val.length; omega),LoopRun.peek h]
      simp only [bind_ok,bald_layout_merge_types.OutputSectionId.index,number_]
      by_cases e : order.val[index.val] = x
      · rw [ite_eq_left e]; exact .inr ⟨_,rfl,index,rfl,by rw [h,e]⟩
      · rw [ite_eq_right e]
        obtain ⟨j,j1,j1',j2⟩ := LoopRun.up index (by have := order.property; omega)
        have : index.val ≠ n := fun same => by
          subst same; exact e (Option.some.inj (h.symm.trans at_))
        exact .inl ⟨j,by simp only [j1,j1',lift,bind_ok],by omega,j2,by omega⟩)
    0 0#usize ⟨rfl,Nat.zero_le _⟩
  exact ⟨i,go,f⟩

/-- `note_ends` before sections leave the order, and `renumber_notes` after it: every group whose ends stay keeps them. -/
theorem notes_kept (groups : Slice Group) (before order : Slice Id)
    (stay : ∀ g ∈ groups.val, (∃ x ∈ order.val, before.val[g.1.val]? = some x) ∧ ∃ x ∈ order.val, before.val[g.2.1.val]? = some x) :
    ∃ ends out, note_ends groups before = ok ends ∧ renumber_notes ends.slice order = ok out ∧
      List.Forall₂ (Moved before.val order.val) groups.val out.val := by
  have room := groups.property
  obtain ⟨ends,go,len,all_⟩ := LoopRun.run (fun (a : alloc.vec.Vec (Id × Id × Std.U64) × Std.Usize) => note_ends_loop.body groups before a.1 a.2) groups.val.length
    (fun k a => a.2.val = k ∧ k ≤ groups.val.length ∧ a.1.val.length = k ∧ ∀ j < k, ∀ g : Group, groups.val[j]? = some g →
      ∃ e : Id × Id × Std.U64, a.1.val[j]? = some e ∧ before.val[g.1.val]? = some e.1 ∧ before.val[g.2.1.val]? = some e.2.1 ∧ e.2.2 = g.2.2)
    (fun (r : alloc.vec.Vec (Id × Id × Std.U64)) => r.val.length = groups.val.length ∧ ∀ (j : Nat) (g : Group), groups.val[j]? = some g →
      ∃ e : Id × Id × Std.U64, r.val[j]? = some e ∧ before.val[g.1.val]? = some e.1 ∧ before.val[g.2.1.val]? = some e.2.1 ∧ e.2.2 = g.2.2) (by
      rintro k ⟨v,index⟩ ⟨rfl,le,len,all_⟩
      dsimp only at le len all_ ⊢
      unfold note_ends_loop.body
      by_cases lt : index.val < groups.val.length
      · have h := List.getElem?_eq_getElem lt
        generalize groups.val[index.val] = g at h
        obtain ⟨a,b,c⟩ := g
        obtain ⟨⟨x,-,fx⟩,y,-,fy⟩ := stay _ (List.mem_of_getElem? h)
        dsimp only at fx fy
        obtain ⟨w,w1,w2⟩ := Straight.result (alloc.vec.Vec.push_spec v (x,y,c) (by rw [len]; omega))
        obtain ⟨j,j1,j1',j2⟩ := LoopRun.up index (by omega)
        refine .inl ⟨(w,j),?_,lt,j2,lt,by dsimp only; rw [w2,List.length_append,len]; rfl,fun i less t ht => ?_⟩
        · rw [ite_eq_left (by simpa using lt),LoopRun.peek h]
          refine (Straight.pass (rfl : _ = ok (a,b,c)) _).trans ?_
          refine (Straight.pass (LoopRun.peek fx) _).trans ?_
          refine (Straight.pass (LoopRun.peek fy) _).trans ?_
          refine (Straight.pass w1 _).trans ?_
          simp only [j1,j1',lift,bind_ok]
        · dsimp only
          rw [w2]
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ less) with l | rfl
          · obtain ⟨e,f,rest⟩ := all_ i l t ht
            exact ⟨e,by rw [List.getElem?_append_left (by omega)]; exact f,rest⟩
          · obtain rfl : (a,b,c) = t := by rw [h] at ht; exact Option.some.inj ht
            exact ⟨(x,y,c),by rw [← len]; simp,fx,fy,rfl⟩
      · exact .inr ⟨v,by rw [ite_eq_right (by simpa using lt)],by omega,fun j g h => all_ j (by have := (List.getElem?_eq_some_iff.mp h).1; omega) g h⟩)
    0 (alloc.vec.Vec.with_capacity _ (Slice.len groups),0#usize) ⟨rfl,Nat.zero_le _,rfl,by omega⟩
  obtain ⟨out,go',len',all'⟩ := LoopRun.run (fun a => renumber_notes_loop.body ends.slice order a.1 a.2) groups.val.length
    (fun k a => a.2.val = k ∧ k ≤ groups.val.length ∧ a.1.val.length = k ∧
      ∀ j < k, ∀ g, groups.val[j]? = some g → ∃ h, a.1.val[j]? = some h ∧ Moved before.val order.val g h)
    (fun r => r.val.length = groups.val.length ∧ ∀ j g, groups.val[j]? = some g → ∃ h, r.val[j]? = some h ∧ Moved before.val order.val g h) (by
      rintro k ⟨v,index⟩ ⟨rfl,le,lenv,done_⟩
      dsimp only at le lenv done_ ⊢
      unfold renumber_notes_loop.body
      by_cases lt : index.val < groups.val.length
      · have h := List.getElem?_eq_getElem lt
        generalize groups.val[index.val] = g at h
        obtain ⟨⟨x,mx,fx⟩,y,my,fy⟩ := stay g (List.mem_of_getElem? h)
        obtain ⟨⟨p,q,r⟩,fe,e1,e2,e3⟩ := all_ index.val g h
        dsimp only at e1 e2 e3
        obtain ⟨i,i1,i2⟩ := position_ p order (Option.some.inj (fx.symm.trans e1) ▸ mx)
        obtain ⟨l,l1,l2⟩ := position_ q order (by rw [fy] at e2; exact Option.some.inj e2 ▸ my)
        obtain ⟨w,w1,w2⟩ := Straight.result (alloc.vec.Vec.push_spec v (i,l,r) (by rw [lenv]; omega))
        obtain ⟨j,j1,j1',j2⟩ := LoopRun.up index (by omega)
        have moved : Moved before.val order.val g (i,l,r) := ⟨⟨_,e1,i2⟩,⟨_,e2,l2⟩,e3⟩
        refine .inl ⟨(w,j),?_,lt,j2,lt,by dsimp only; rw [w2,List.length_append,lenv]; rfl,fun m less t ht => ?_⟩
        · have fe : ends.slice.val[index.val]? = some (p,q,r) := fe
          rw [ite_eq_left (by simp only [UScalar.lt_equiv,Slice.len_val]; show index.val < ends.val.length; omega),LoopRun.peek fe]
          have inner : (do
              let o1 ← position q order
              match o1 with
              | none => ok v
              | some last1 => alloc.vec.Vec.push v (i,last1,r)) = ok w := by
            simp only [l1,bind_ok]; exact w1
          refine (Straight.pass (rfl : _ = ok (p,q,r)) _).trans ?_
          refine (Straight.pass i1 _).trans ?_
          refine (Straight.pass inner _).trans ?_
          simp only [j1,j1',lift,bind_ok]
        · dsimp only
          rw [w2]
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ less) with l | rfl
          · obtain ⟨h,f,rest⟩ := done_ m l t ht
            exact ⟨h,by rw [List.getElem?_append_left (by omega)]; exact f,rest⟩
          · obtain rfl : g = t := by rw [h] at ht; exact Option.some.inj ht
            exact ⟨_,by rw [← lenv]; simp,moved⟩
      · refine .inr ⟨v,by rw [ite_eq_right (by simp only [UScalar.lt_equiv,Slice.len_val]; show ¬index.val < ends.val.length; omega)],by omega,
          fun j g h => done_ j (by have := (List.getElem?_eq_some_iff.mp h).1; omega) g h⟩)
    0 (alloc.vec.Vec.with_capacity _ (Slice.len ends.slice),0#usize) ⟨rfl,Nat.zero_le _,rfl,by omega⟩
  refine ⟨ends,out,go,go',List.forall₂_iff_get.mpr ⟨len'.symm,fun i h h' => ?_⟩⟩
  obtain ⟨t,f,k⟩ := all' i _ (List.getElem?_eq_getElem h)
  have : out.val[i] = t := (List.getElem?_eq_some_iff.mp f).2
  simp only [List.get_eq_getElem]
  rw [this]; exact k

#print axioms emptied
#print axioms segments_kept
#print axioms notes_kept
end SegmentNumbers
