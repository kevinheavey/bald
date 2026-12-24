import BaldStage

/-! The groups that compete in the reference, file by file in the order in which it loads Bald's files. -/
namespace BaldStage

open Classical in
open LinkResolve (Object select competing) in
/-- So the groups that compete in the reference are those of Bald's files, one file after the other. This is for links without
`.gnu.linkonce` sections. -/
theorem competing_turns {m : Match} {i : LinkResolve.Input} {l : List Nat} (perm : l.Perm (List.range m.slots.length)) (once : m.slots.Nodup)
    (single : ((select i).map Object.fileSlot).Nodup) (plain : ∀ o ∈ select i, o.linkonce.entries = [])
    (covers : ∀ o ∈ select i, o.groups ≠ [] → ∃ s ∈ m.slots, o.fileSlot = some s)
    (turns : (l.filter fun a => decide (Grouped m i a)).Pairwise fun a b => m.turn i a ≤ m.turn i b) :
    competing (select i) = l.flatMap fun a => ((m.object i a).map (·.groups)).getD [] := by
  have simple : competing (select i) = ((select i).filter fun o => decide (o.groups ≠ [])).flatMap Object.groups := by
    have : competing (select i) = (select i).flatMap Object.groups := by
      unfold competing
      rw [List.flatMap_def,List.flatMap_def]
      refine congrArg List.flatten (List.map_congr_left fun o m => ?_)
      rw [plain o m,List.flatMap_nil,List.append_nil]
    rw [this]
    generalize select i = os
    induction os with
    | nil => rfl
    | cons o os ih => rw [List.flatMap_cons,ih,List.filter_cons]; split <;> simp_all
  have found {a x} (h : m.object i a = some x) : x ∈ select i ∧ m.slots[a]? = x.fileSlot ∧ x.fileSlot ≠ none := by
    unfold Match.object at h
    obtain ⟨n,slot,h⟩ := Option.bind_eq_some_iff.mp h
    have : x.fileSlot = some n := by simpa using List.find?_some h
    exact ⟨List.mem_of_find?_eq_some h,by rw [slot,this],by rw [this]; simp⟩
  have unique {x y} (mx : x ∈ select i) (my : y ∈ select i) (eq : x.fileSlot = y.fileSlot) : x = y := List.inj_on_of_nodup_map single mx my eq
  have grouped {a} : Grouped m i a ↔ ∃ x, m.object i a = some x ∧ x.groups ≠ [] := by
    constructor
    · rintro ⟨x,h,g⟩
      exact ⟨x,h,g.resolve_right fun h' => h' (plain x (found h).1)⟩
    · rintro ⟨x,h,g⟩; exact ⟨x,h,.inl g⟩
  have right : (l.flatMap fun a => ((m.object i a).map (·.groups)).getD []) =
      ((l.filter fun a => decide (Grouped m i a)).filterMap (m.object i)).flatMap Object.groups := by
    clear perm turns
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.flatMap_cons,ih,List.filter_cons]
      by_cases g : Grouped m i a
      · obtain ⟨x,h,_⟩ := grouped.mp g
        rw [ite_eq_left (by simpa using g),List.filterMap_cons,h]; simp
      · rw [ite_eq_right (by simpa using g)]
        cases h : m.object i a with
        | none => rfl
        | some x => simp [show x.groups = [] from by_contra fun e => g (grouped.mpr ⟨x,h,e⟩)]
  rw [simple,right]
  refine congrArg (List.flatMap Object.groups) ?_
  let pos (o : Object) : Nat := ((select i).map Object.fileSlot).idxOf o.fileSlot
  have place {k} (hk : k < (select i).length) : pos (select i)[k] = k := by
    have := single.idxOf_getElem k (by simpa using hk)
    simpa [pos] using this
  have rising : (select i).Pairwise fun x y => pos x ≤ pos y := by
    rw [List.pairwise_iff_getElem]
    intro p q hp hq lt
    rw [place hp,place hq]; omega
  have nodup : (l.filter fun a => decide (Grouped m i a)).Nodup := (perm.nodup_iff.mpr List.nodup_range).filter _
  refine List.Perm.eq_of_pairwise (le := fun x y => pos x ≤ pos y) ?_ (rising.filter _) ?_ ?_
  · intro x y mx my le ge
    have mx := (List.mem_filter.mp mx).1
    obtain ⟨a,_,h⟩ := List.mem_filterMap.mp my
    have my := (found h).1
    obtain ⟨p,hp,rfl⟩ := List.getElem_of_mem mx
    obtain ⟨q,hq,rfl⟩ := List.getElem_of_mem my
    rw [place hp,place hq] at le ge
    have : p = q := by omega
    subst this; rfl
  · rw [List.pairwise_filterMap]
    refine turns.imp fun {a b} le x hx y hy => ?_
    unfold Match.turn at le
    rwa [(found hx).2.1,(found hy).2.1] at le
  · refine (List.perm_ext_iff_of_nodup ((List.Nodup.of_map _ single).filter _) ?_).mpr fun o => ?_
    · refine nodup.filterMap fun a b x hx hy => ?_
      have hx := found (Option.mem_def.mp hx)
      have hy := found (Option.mem_def.mp hy)
      obtain ⟨n,is⟩ := Option.ne_none_iff_exists'.mp hx.2.2
      have ax := hx.2.1.trans is
      have lt := (List.getElem?_eq_some_iff.mp ax).1
      exact (once.getElem?_inj lt).mp (hx.2.1.trans hy.2.1.symm)
    · rw [List.mem_filter,List.mem_filterMap]
      constructor
      · rintro ⟨mo,g⟩
        have g : o.groups ≠ [] := by simpa using g
        obtain ⟨n,mn,slot⟩ := covers o mo g
        obtain ⟨a,ha,rfl⟩ := List.getElem_of_mem mn
        have obj : m.object i a = some o := by
          unfold Match.object
          rw [List.getElem?_eq_getElem ha,Option.bind_some]
          cases h : (select i).find? fun o => o.fileSlot == some m.slots[a] with
          | none =>
            have := List.find?_eq_none.mp h o mo
            simp [slot] at this
          | some x =>
            have eq : x.fileSlot = some m.slots[a] := by simpa using List.find?_some h
            rw [unique (List.mem_of_find?_eq_some h) mo (eq.trans slot.symm)]
        exact ⟨a,List.mem_filter.mpr ⟨perm.mem_iff.mpr (List.mem_range.mpr ha),by simpa using grouped.mpr ⟨o,obj,g⟩⟩,obj⟩
      · rintro ⟨a,ma,obj⟩
        have g : Grouped m i a := by simpa using (List.mem_filter.mp ma).2
        obtain ⟨x,h,g⟩ := grouped.mp g
        rw [obj,Option.some.injEq] at h
        exact ⟨(found obj).1,by simpa [h] using g⟩

#print axioms competing_turns
end BaldStage
