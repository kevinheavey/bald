import LinkRetainedSlots

/-! Transport the actual loader guarantees from a job with reservations
to the original request. No inspection of the resulting file is needed
on the repair path. -/
namespace LinkRetained
open LinkPlan LinkObjects LinkReference

private theorem smaller {p : Part} {n : Nat} {a : Base} {h : Program} (pos : 0 < p.size) (bound : p.size ≤ n)
    (ok : Houses {p with size := n} a h) : Houses p a h := by
  obtain ⟨kind,flags,start,inside,align⟩ := ok
  refine ⟨kind,flags,start,?_,align⟩
  cases split : p.zeroFill <;>
    simp only [split,Bool.false_eq_true,ite_true,ite_false] at inside ⊢
  · have bigger := Nat.lt_of_lt_of_le pos bound
    refine ⟨Nat.le_trans (Nat.add_le_add_left bound _) inside.1,?_⟩
    simpa only [coordinate,ite_eq_right (Nat.ne_of_gt bigger),ite_eq_right (Nat.ne_of_gt pos)]
      using inside.2
  · exact ⟨inside.1,Nat.le_trans (Nat.add_le_add_left bound _) inside.2.1,
      Or.inr (Or.resolve_left inside.2.2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le pos bound)))⟩

private theorem apart {l : Layout} (m : Memo) (ps : List Part) (p q : Part)
    (ok : Apart l (reserve m ps p) (reserve m ps q)) : Apart l p q := by
  rcases ok with h | h
  · exact .inl (Nat.le_trans (Nat.add_le_add_left (capacity m ps p).1 _) h)
  · exact .inr (Nat.le_trans (Nat.add_le_add_left (capacity m ps q).1 _) h)

/-- A reservation keeps the alignment of an input, and an empty input stays empty in it. -/
private theorem owned {m : Memo} {j : Job} {l : Layout} {h : Program} {aligned : Nat → Prop}
    (ok : ∃ p ∈ (propose m j).parts, aligned p.alignment ∧ BssInput l h p) :
    ∃ p ∈ j.parts, aligned p.alignment ∧ BssInput l h p := by
  obtain ⟨p,mem,align,zero,pos,inside⟩ := ok
  obtain ⟨q,live,rfl⟩ := List.mem_map.mp mem
  have original : 0 < q.size := by
    by_cases absent : q.size = 0
    · rwa [empty_size m _ absent] at pos
    exact Nat.pos_of_ne_zero absent
  exact ⟨q,(permutation m j).mem_iff.mp live,align,zero,original,
    smaller original (capacity m (order m j) q).1 inside⟩

private theorem unscripted {m : Memo} {j : Job} {l : Layout} {h : Program} {table : Nat}
    (plain : j.options.script = none) : ¬ ScriptBss (propose m j) l table h := by
  rintro ⟨src,script,_⟩
  simp [propose,plain] at script

/-- A load past EOF still needs a real, nonempty BSS owner after
removing the reservation. Padding cannot create one from an empty input.
There is no script on the retained path. -/
private theorem unpad_static {m : Memo} {j : Job} {l : Layout} {h : Program} {size table : Nat}
    (plain : j.options.script = none) (ok : Static size h (propose m j) l table) :
    Static size h j l table := by
  refine ⟨ok.1,ok.2.1,ok.2.2.1,fun load => ?_⟩
  obtain ⟨extent,rest⟩ := ok.2.2.2 load
  refine ⟨extent.imp_right ?_,rest⟩
  rintro ⟨empty,tail,bound⟩
  refine ⟨empty,tail.imp_right (Or.imp ?_ ?_),bound⟩
  · rintro ⟨wide,offset,positive,owner⟩
    exact ⟨wide,offset,positive,.inl (owned (aligned := (· = h.align)) (owner.resolve_right (unscripted plain)))⟩
  · rintro ⟨offset,positive,owner⟩
    exact ⟨offset,positive,.inl
      (owned (aligned := fun a => h.align ≤ page ∨ a = h.align) (owner.resolve_right (unscripted plain)))⟩

theorem unpad {m : Memo} {j : Job} {l : Layout} {b : ByteArray}
    (plain : j.options.script = none) (ok : Implements (propose m j) l b) :
    Implements j l b := by
  obtain ⟨⟨header,⟨absolute,placed,separate,_⟩,legal,ordered,covered⟩,fields⟩ := ok
  let ps := order m j
  have perm : ps.Perm j.parts := permutation m j
  have mem (p : Part) (live : p ∈ j.parts) : reserve m ps p ∈ (propose m j).parts :=
    List.mem_map_of_mem (perm.mem_iff.mpr live)
  -- Both physical addresses and fill bytes are checked by replaying the
  -- script. Neither job has a script on the retained path.
  have original : Header j l b := by
    simpa [Header,Packing.PhysicalAt,ScriptFill.Matches,propose,plain] using header
  refine ⟨⟨original,⟨absolute,fun p h => placed (reserve m ps p) (mem p h),?_,?_⟩,
    fun h load => unpad_static plain (legal h load),ordered,?_⟩,fields⟩
  · have pair : ps.Pairwise (fun p q => Apart l (reserve m ps p) (reserve m ps q)) :=
      List.pairwise_map.mp separate
    exact (perm.pairwise_iff (R := Apart l) (fun h => Or.symm h)).mp
      (pair.imp (fun {p q} => apart m ps p q))
  · simp [ScriptAt,plain]
  · intro p live
    have span := covered _ (mem p live)
    by_cases empty : p.size = 0
    · rwa [empty_size m ps empty] at span
    have pos := Nat.pos_of_ne_zero empty
    obtain ⟨h,load,inside⟩ := span.load (Nat.lt_of_lt_of_le pos (capacity m ps p).1)
    rw [Placement,ite_eq_right empty]
    exact ⟨h,load,smaller pos (capacity m ps p).1 inside⟩

end LinkRetained
