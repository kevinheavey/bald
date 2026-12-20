import VariantRows

/-! Preservation for the entire vector, including the append-and-rewrite
case and the in-place change of a disposable singleton's class. -/
open Aeneas Aeneas.Std Result variants
namespace Wasm.Signature

variable {xs : Rows} {i : Slot} {e s : Entry} {u : Update}

theorem Valid.keys (v : Valid xs i) : (xs.map Prod.fst).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro a b eq
  have la : a.val < xs.length := by simpa using a.isLt
  have lb : b.val < xs.length := by simpa using b.isLt
  simp only [List.getElem_map] at eq
  exact Fin.ext (v.unique (List.getElem?_eq_getElem la) (List.getElem?_eq_getElem lb) eq)

theorem Safe.extendKeys (h : Safe xs e u s) (v : Valid xs i) :
    ((extended xs e u).map Prod.fst).Nodup := by
  unfold extended
  split
  · rename_i added
    rw [List.map_append,List.map_singleton,List.nodup_append_comm,List.singleton_append,
      List.nodup_cons]
    refine ⟨?_,v.keys⟩
    intro existsKey
    obtain ⟨a,mem,same⟩ := List.mem_map.mp existsKey
    exact (h.fresh added).1 a mem same.symm
  · exact v.keys

theorem Safe.keys (h : Safe xs e u s) (v : Valid xs i) : ((after xs e u).map Prod.fst).Nodup := by
  have base := h.extendKeys v
  unfold after
  split
  · exact base
  · rename_i j slot edit
    obtain ⟨_,_,inBounds,p,found,allow⟩ := h.target edit
    by_cases same : p.1 = slot.1
    · suffices eq : ((extended xs e u).set j.val slot).map Prod.fst =
          (extended xs e u).map Prod.fst by rw [eq]; exact base
      apply List.ext_getElem?
      intro k
      rw [List.getElem?_map,List.getElem?_map,List.getElem?_set]
      split
      · rename_i eq
        have room : j.val < (extended xs e u).length := by rw [extended_len,count]; omega
        rw [← eq,ite_eq_left room,old_slot _ _ inBounds,found]
        simp only [Option.map_some,same]
      · rfl
    · obtain ⟨one,_,no,_⟩ := allow same
      have len : (((extended xs e u).set j.val slot).map Prod.fst).length = 1 := by
        simp [extended,no,one]
      obtain ⟨a,eq⟩ := List.length_eq_one_iff.mp len
      simp [eq]

theorem Safe.valid (h : Safe xs e u s) (v : Valid xs i) :
    Valid (after xs e u) u.primary := by
  refine ⟨.inr (List.getElem?_eq_some_iff.mp h.leader).choose,?_,?_⟩
  · intro j k a b ha hb same
    obtain ⟨lj,eqj⟩ := List.getElem?_eq_some_iff.mp ha
    obtain ⟨lk,eqk⟩ := List.getElem?_eq_some_iff.mp hb
    apply ((h.keys v).getElem_inj_iff (hi := by simpa using lj) (hj := by simpa using lk)).mp
    simp only [List.getElem_map,eqj,eqk,same]
  · intro a mem
    rw [after_len]
    rcases h.kept with one|⟨all,used⟩
    · exact .inl one
    right
    obtain ⟨j,found⟩ := List.mem_iff_getElem?.mp mem
    by_cases eq : j = u.primary.val
    · subst j
      have same : s = a := Option.some.inj (h.leader.symm.trans found)
      exact same ▸ used
    rw [h.other eq] at found
    have orig := List.mem_of_getElem? found
    unfold extended at orig
    split at orig
    · rename_i added
      rcases List.mem_append.mp orig with before|last
      · exact all _ before
      · have present := (h.fresh added).2
        rcases present with empty|yes
        · have current := (List.getElem?_eq_some_iff.mp h.leader).choose
          have size := (List.getElem?_eq_some_iff.mp found).choose
          simp [extended_len,count,empty,added] at size
          simp [after_len,count,empty,added] at current
          omega
        · exact (List.mem_singleton.mp last).symm ▸ yes
    · exact all _ orig

#print axioms Safe.valid

end Wasm.Signature
