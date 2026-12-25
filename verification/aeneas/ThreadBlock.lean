import ElfReplaceTls
import YieldLoop

/-! The thread-local block when a patch lays it out afresh: no two sections share a byte, and each is aligned. -/
open Aeneas Aeneas.Std Result ControlFlow bald_elf_replace_tls
open PartialLoop (Gives)
namespace ThreadBlock
set_option linter.unusedSimpArgs false

/-- Whether a section is zero-filled, its size and its alignment. -/
abbrev Sec := Bool × Std.U64 × Std.U64
/-- An alignment of 0 means none, as 1 does. -/
def Sec.step (s : Sec) : Nat := max s.2.2.val 1
def cost (l : List Sec) : Nat := (l.map fun s => s.2.1.val + Sec.step s).sum

private theorem rounded {x d n : Std.U64} (run : core.num.U64.next_multiple_of x d = ok n) :
    d.val ∣ n.val ∧ x.val ≤ n.val ∧ n.val < x.val + d.val := by
  have spec := UScalar.checked_next_multiple_of_spec x d
  unfold core.num.U64.next_multiple_of UScalar.next_multiple_of at run
  split at run
  · rename_i e
    rw [e] at spec
    obtain rfl := by simpa using run
    obtain ⟨pos,is⟩ := spec
    rw [is]
    unfold UScalar.roundUp
    have a := Nat.div_add_mod (x.val + d.val - 1) d.val
    have b := Nat.mod_lt (x.val + d.val - 1) pos
    exact ⟨Nat.dvd_mul_right _ _,by omega,by omega⟩
  · simp at run

/-- After the sections `done`: those of the kind have their places from `from_` up to `end_`, one behind the other. -/
structure Placed (zeroed : Bool) (from_ end_ : Nat) (done_ : List Sec) (was off : List Std.U64) : Prop where
  count : off.length = was.length
  low : from_ ≤ end_
  each : ∀ (i : Nat) (s : Sec) (o : Std.U64), done_[i]? = some s → s.1 = zeroed → off[i]? = some o →
    from_ ≤ o.val ∧ Sec.step s ∣ o.val ∧ o.val + s.2.1.val ≤ end_
  order : ∀ (i j : Nat) (s t : Sec) (o p : Std.U64), i < j → done_[i]? = some s → done_[j]? = some t → s.1 = zeroed → t.1 = zeroed →
    off[i]? = some o → off[j]? = some p → o.val + s.2.1.val ≤ p.val
  others : ∀ i : Nat, (∀ s, done_[i]? = some s → s.1 ≠ zeroed) → off[i]? = was[i]?

theorem fill_exact (sections : Slice Sec) (zeroed : Bool) (at_ : Std.U64) (offsets : Slice Std.U64)
    (small : at_.val + cost sections.val < 2^64) : Gives (fill sections zeroed at_ offsets) fun r =>
      Placed zeroed at_.val r.1.val sections.val offsets.val r.2.val ∧ r.1.val ≤ at_.val + cost sections.val := by
  unfold fill
  refine Gives.step fun it start => Gives.step fun it2 start2 => ?_
  obtain rfl : (⟨sections,0⟩ : core.slice.iter.Iter Sec) = it := by simpa [core.slice.Slice.iter] using start
  obtain rfl : ⟨⟨sections,0⟩,0#usize⟩ = it2 := by
    simpa [core.iter.traits.iterator.Iterator.enumerate.trait_default,core.iter.traits.iterator.Iterator.enumerate.default] using start2
  unfold fill_loop
  obtain ⟨xs,yields,are,numbers⟩ := YieldLoop.numbered_at sections
  refine YieldLoop.ordered yields (fun i (a : Std.U64 × Slice Std.U64) => (i,a.1,a.2))
    (fun before a => Placed zeroed at_.val a.1.val (before.map (·.2)) offsets.val a.2.val ∧ a.1.val ≤ at_.val + cost (before.map (·.2))) ?_ ?_
    (a := (at_,offsets)) ⟨⟨rfl,Nat.le_refl _,by simp,by simp,fun _ _ => rfl⟩,by simp [cost]⟩
  · rintro i j ⟨n,kind,size,align⟩ ⟨now,off⟩ before rest next whole ⟨p,most⟩
    dsimp only at p most
    have place : n.val = before.length := numbers before _ rest whole
    have room : cost (before.map (·.2)) + (size.val + Sec.step (kind,size,align)) ≤ cost sections.val := by
      rw [← are,← whole]; unfold cost; simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons,List.map_map]; omega
    have total : cost ((before ++ [(n,kind,size,align)]).map (·.2)) = cost (before.map (·.2)) + (size.val + Sec.step (kind,size,align)) := by
      unfold cost; simp
    have past {k : Nat} {s : Sec} (h : ((before ++ [(n,kind,size,align)]).map (·.2))[k]? = some s) :
        (before.map (·.2))[k]? = some s ∨ k = n.val ∧ s = (kind,size,align) := by
      rw [List.map_append] at h
      by_cases lt : k < before.length
      · rw [List.getElem?_append_left (by simpa using lt)] at h; exact .inl h
      · rw [List.getElem?_append_right (by simpa using lt)] at h
        have := (List.getElem?_eq_some_iff.mp h).1
        have z : k - before.length = 0 := by simpa using this
        simp only [List.length_map,z,List.map_cons,List.getElem?_cons_zero,Option.some.injEq] at h
        exact .inr ⟨by omega,h.symm⟩
    have old {k : Nat} {s : Sec} (h : (before.map (·.2))[k]? = some s) : k < n.val := by
      have := (List.getElem?_eq_some_iff.mp h).1; simp at this; omega
    unfold fill_loop.body
    refine Gives.step fun x got => ?_
    obtain rfl := YieldLoop.same_value (next.symm.trans got)
    change Gives (if kind = zeroed then _ else _) _
    by_cases yes : kind = zeroed
    case neg =>
      have no := yes
      rw [ite_eq_right no]
      refine Gives.ret ⟨(now,off),rfl,⟨p.count,p.low,?_,?_,?_⟩,by rw [total]; dsimp only; omega⟩
      · intro k s o h kd g
        rcases past h with h | ⟨_,rfl⟩
        · exact p.each k s o h kd g
        · exact (no kd).elim
      · intro a b s t o q lt h1 h2 k1 k2 g1 g2
        rcases past h1 with h1 | ⟨_,rfl⟩
        · rcases past h2 with h2 | ⟨_,rfl⟩
          · exact p.order a b s t o q lt h1 h2 k1 k2 g1 g2
          · exact (no k2).elim
        · exact (no k1).elim
      · intro k h
        exact p.others k fun s h' => h s (by rw [List.map_append,List.getElem?_append_left (List.getElem?_eq_some_iff.mp h').1]; exact h')
    case pos =>
      rw [ite_eq_left yes]
      subst yes
      simp only [lift,bind_ok]
      refine Gives.step fun at1 up => Gives.step fun off1 put => ?_
      obtain ⟨dvd,le,lt⟩ := rounded up
      have step : (core.cmp.impls.OrdU64.max align 1#u64).val = Sec.step (kind,size,align) := by simp [Sec.step]
      rw [step] at dvd lt
      obtain ⟨z,add,sum,val⟩ := Straight.plus64 at1 size (by
        have : Std.U64.max = 2^64 - 1 := by simp [Std.U64.max,Std.U64.numBits]
        omega)
      have val : z.val = at1.val + size.val := val
      have set : n.val < off.val.length ∧ off1.val = off.val.set n.val at1 := by
        unfold Slice.update at put
        split at put
        · simp at put
        · rename_i x e
          obtain rfl := YieldLoop.same_value put
          exact ⟨(List.getElem?_eq_some_iff.mp e).1,by simp⟩
      simp only [add,sum,bind_ok]
      have here {o : Std.U64} (g : off1.val[n.val]? = some o) : o = at1 := by
        rw [set.2,List.getElem?_set_self set.1] at g; exact (Option.some.inj g).symm
      have away {k : Nat} (h : k ≠ n.val) : off1.val[k]? = off.val[k]? := by rw [set.2,List.getElem?_set_ne (Ne.symm h)]
      refine Gives.ret ⟨(z,off1),rfl,⟨by rw [set.2,List.length_set]; exact p.count,by have := p.low; dsimp only; omega,?_,?_,?_⟩,by rw [total]; dsimp only; omega⟩
      · intro k s o h kd g
        rcases past h with h | ⟨rfl,rfl⟩
        · have := old h
          rw [away (by omega)] at g
          obtain ⟨a,b,c⟩ := p.each k s o h kd g
          exact ⟨a,b,by dsimp only; omega⟩
        · obtain rfl := here g
          exact ⟨by have := p.low; omega,dvd,by dsimp only; omega⟩
      · intro a b s t o q lt' h1 h2 k1 k2 g1 g2
        rcases past h2 with h2 | ⟨rfl,rfl⟩
        · have := old h2
          rcases past h1 with h1 | ⟨e,_⟩
          · rw [away (by omega)] at g1 g2
            exact p.order a b s t o q lt' h1 h2 k1 k2 g1 g2
          · omega
        · rcases past h1 with h1 | ⟨e,_⟩
          · obtain rfl := here g2
            rw [away (by omega)] at g1
            have := (p.each a s o h1 k1 g1).2.2
            omega
          · omega
      · intro k h
        have ne : k ≠ n.val := fun e => h (kind,size,align) (by rw [e,place]; simp) rfl
        rw [away ne]
        exact p.others k fun s h' => h s (by rw [List.map_append,List.getElem?_append_left (List.getElem?_eq_some_iff.mp h').1]; exact h')
  · rintro i j ⟨now,off⟩ stop ⟨p,most⟩
    unfold fill_loop.body
    refine Gives.step fun x got => ?_
    obtain rfl := YieldLoop.same_value (stop.symm.trans got)
    rw [are] at p most
    exact Gives.ret ⟨p,most⟩

theorem strictest_exact (sections : Slice Sec) (zeroed : Bool) : Gives (strictest sections zeroed) fun most =>
    1 ≤ most.val ∧ most.val ≤ cost sections.val + 1 ∧ ∀ s ∈ sections.val, s.1 = zeroed → Sec.step s ≤ most.val := by
  unfold strictest
  refine Gives.step fun it start => ?_
  obtain rfl : (⟨sections,0⟩ : core.slice.iter.Iter Sec) = it := by
    simpa [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,core.slice.Slice.iter] using start
  unfold strictest_loop
  refine YieldLoop.along (core.iter.traits.iterator.Iterator.Yields.ofSlice sections 0) (fun i (a : Std.U64) => (i,a))
    (fun before (a : Std.U64) => 1 ≤ a.val ∧ a.val ≤ cost before + 1 ∧ ∀ s ∈ before, s.1 = zeroed → Sec.step s ≤ a.val) ?_ ?_
    ⟨Nat.le_refl _,by simp [cost],by simp⟩
  · rintro i j ⟨kind,size,align⟩ now before next _ ⟨one,few,all_⟩
    unfold strictest_loop.body
    refine Gives.step fun x got => ?_
    obtain rfl := YieldLoop.same_value (next.symm.trans got)
    have total : cost (before ++ [(kind,size,align)]) = cost before + (size.val + Sec.step (kind,size,align)) := by unfold cost; simp
    have step : Sec.step (kind,size,align) = max align.val 1 := rfl
    change Gives (if kind = zeroed then _ else _) _
    by_cases yes : kind = zeroed
    · rw [ite_eq_left yes]
      have most : (core.cmp.impls.OrdU64.max align now).val = max align.val now.val := by simp
      refine Gives.step fun m is => ?_
      obtain rfl := YieldLoop.same_value is
      refine Gives.ret ⟨_,rfl,by omega,by rw [total]; omega,fun s m k => ?_⟩
      rcases List.mem_append.mp m with m | m
      · have := all_ s m k; omega
      · obtain rfl := List.mem_singleton.mp m; omega
    · rw [ite_eq_right yes]
      refine Gives.ret ⟨_,rfl,one,by rw [total]; omega,fun s m k => ?_⟩
      rcases List.mem_append.mp m with m | m
      · exact all_ s m k
      · obtain rfl := List.mem_singleton.mp m; exact (yes k).elim
  · rintro i j now stop all_
    unfold strictest_loop.body
    refine Gives.step fun x got => ?_
    obtain rfl := YieldLoop.same_value (stop.symm.trans got)
    exact Gives.ret (by simpa using all_)

/-- **The block.** Each section has its own bytes, at an offset with its alignment: initialized data first, and the zero-filled data after it,
which is in no file. The block's own alignment is as strict as each section's. -/
theorem laid_exact (sections : Slice Sec) (small : 3 * cost sections.val + 2 < 2^64) : Gives (Rebuilt.lay_out sections) fun r =>
    r.1.val.length = sections.val.length ∧ r.2.initialized.val ≤ r.2.zeroed.val ∧ r.2.zeroed.val ≤ r.2.size.val ∧
    r.2.zeroed_align.val ∣ r.2.zeroed.val ∧
    (∀ (i : Nat) (s : Sec) (o : Std.U64), sections.val[i]? = some s → r.1.val[i]? = some o → Sec.step s ∣ o.val ∧ Sec.step s ≤ r.2.align.val ∧
      if s.1 then r.2.zeroed.val ≤ o.val ∧ o.val + s.2.1.val ≤ r.2.size.val else o.val + s.2.1.val ≤ r.2.initialized.val) ∧
    ∀ (i j : Nat) (s t : Sec) (o p : Std.U64), i ≠ j → sections.val[i]? = some s → sections.val[j]? = some t → r.1.val[i]? = some o →
      r.1.val[j]? = some p → o.val + s.2.1.val ≤ p.val ∨ p.val + t.2.1.val ≤ o.val := by
  unfold Rebuilt.lay_out
  dsimp only
  refine Gives.step fun v made => ?_
  have made := YieldLoop.filled core.clone.CloneU64 0#u64 _ (fun _ => rfl) _ made
  refine Gives.step fun ⟨s0,back0⟩ view => Gives.step fun ⟨initialized,s1⟩ one => Gives.step fun a0 strict0 => Gives.step fun a1 strict1 =>
    Gives.step fun zeroed up => Gives.step fun ⟨s2,back1⟩ view1 => Gives.step fun ⟨size,s3⟩ two => Gives.step fun a most => Gives.ret ?_
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (YieldLoop.same_value view)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (YieldLoop.same_value view1)
  obtain rfl := YieldLoop.same_value most
  have few : (Slice.len sections).val = sections.val.length := by simp
  have start : v.slice.val = List.replicate sections.val.length 0#u64 := by rw [← few]; exact made
  obtain ⟨p,low⟩ := fill_exact _ _ _ _ (by change 0 + _ < _; omega) _ one
  obtain ⟨a01,a02,a0s⟩ := strictest_exact _ _ _ strict0
  obtain ⟨a11,a12,a1s⟩ := strictest_exact _ _ _ strict1
  obtain ⟨dvd,le,lt⟩ := rounded up
  have zero : (0#u64 : Std.U64).val = 0 := rfl
  dsimp only at p low
  rw [zero] at low
  obtain ⟨q,_⟩ := fill_exact _ _ _ _ (by omega) _ two
  dsimp only at q
  have most : (core.cmp.impls.OrdU64.max a0 a1).val = max a0.val a1.val := by simp
  -- What the second pass leaves alone.
  have first {i : Nat} {s : Sec} (h : sections.val[i]? = some s) (k : s.1 = false) : s3.val[i]? = s1.val[i]? :=
    q.others i fun t h' => by rw [h] at h'; obtain rfl := Option.some.inj h'; rw [k]; simp
  refine ⟨by change s3.val.length = _; rw [q.count]; rw [p.count,start,List.length_replicate],le,q.low,dvd,?_,?_⟩
  · intro i s o h g
    change s3.val[i]? = some o at g
    dsimp only
    rw [most]
    have mem := List.mem_of_getElem? h
    cases k : s.1 with
    | true =>
      obtain ⟨x,y,z⟩ := q.each i s o h k g
      have := a1s s mem k
      exact ⟨y,by omega,by simp only [ite_true]; exact ⟨x,z⟩⟩
    | false =>
      obtain ⟨x,y,z⟩ := p.each i s o h k (first h k ▸ g)
      have := a0s s mem k
      exact ⟨y,by omega,by simpa using z⟩
  · intro i j s t o r ne h1 h2 g1 g2
    change s3.val[i]? = some o at g1
    change s3.val[j]? = some r at g2
    cases k1 : s.1 <;> cases k2 : t.1
    · rw [first h1 k1] at g1; rw [first h2 k2] at g2
      rcases Nat.lt_or_gt_of_ne ne with lt | lt
      · exact .inl (p.order i j s t o r lt h1 h2 k1 k2 g1 g2)
      · exact .inr (p.order j i t s r o lt h2 h1 k2 k1 g2 g1)
    · rw [first h1 k1] at g1
      have := (p.each i s o h1 k1 g1).2.2
      have := (q.each j t r h2 k2 g2).1
      exact .inl (by omega)
    · rw [first h2 k2] at g2
      have := (p.each j t r h2 k2 g2).2.2
      have := (q.each i s o h1 k1 g1).1
      exact .inr (by omega)
    · rcases Nat.lt_or_gt_of_ne ne with lt | lt
      · exact .inl (q.order i j s t o r lt h1 h2 k1 k2 g1 g2)
      · exact .inr (q.order j i t s r o lt h2 h1 k2 k1 g2 g1)

#print axioms fill_exact
#print axioms laid_exact

end ThreadBlock
