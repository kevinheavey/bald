import Straight
import MachoDylibPlan

/-! What stays when Bald drops the dylibs that nothing uses. -/
open Aeneas Aeneas.Std Result
open bald_macho_dylib_plan
namespace MachoDylibKeep
set_option linter.unusedSimpArgs false

/-- An unused dylib goes if the options, its own flag or an object's request allow that, but not if an option asks for it by
`-needed` or exports it again. -/
theorem drops_exact (optional : Bool) (u : bald_macho_core.DylibUse) : ∃ r, drops optional u = ok r ∧
    (r = true ↔ (optional = true ∨ u.autolinked = true) ∧ u.needed = false ∧ u.reexport = false) := by
  unfold drops
  cases optional <;> cases h1 : u.autolinked <;> cases h2 : u.needed <;> cases h3 : u.reexport <;> exact ⟨_,rfl,by simp⟩

/-- The rows that are not dropped, in their order. -/
def survivors {α} : List α → List Bool → List α
  | x :: l, b :: d => if b then survivors l d else x :: survivors l d
  | _, _ => []

/-- The place of each kept row among the kept rows, from `n` on. -/
def places : List Bool → Nat → List (Option Nat)
  | [], _ => []
  | true :: d, n => none :: places d n
  | false :: d, n => some n :: places d (n+1)

theorem survivors_nil {α} (l : List α) : survivors l [] = [] := by cases l <;> rfl

private theorem swapped {α} (s : Slice α) (a b : Std.Usize) (h : a.val ≤ b.val) (hb : b.val < s.val.length) :
    ∃ r, core.slice.Slice.swap s a b = ok r ∧ r.val.length = s.val.length ∧ r.val.take (a.val+1) = s.val.take a.val ++ [s.val[b.val]] ∧
      r.val.drop (b.val+1) = s.val.drop (b.val+1) := by
  obtain ⟨x,get1,x_⟩ := Straight.result (Slice.index_usize_spec s a (by change a.val < s.val.length; omega))
  obtain ⟨y,get2,y_⟩ := Straight.result (Slice.index_usize_spec s b hb)
  obtain ⟨s1,set1,s1_⟩ := Straight.result (Slice.update_spec s a y (by change a.val < s.val.length; omega))
  have s1_ : s1.val = s.val.set a.val y := by rw [s1_]; simp
  obtain ⟨s2,set2,s2_⟩ := Straight.result (Slice.update_spec s1 b x (by change b.val < s1.val.length; rw [s1_,List.length_set]; exact hb))
  have s2_ : s2.val = (s.val.set a.val y).set b.val x := by rw [s2_]; simp [s1_]
  refine ⟨s2,(Straight.pass get1 _).trans ((Straight.pass get2 _).trans ((Straight.pass set1 _).trans set2)),by rw [s2_]; simp,?_,?_⟩
  · rw [s2_]
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_take,List.getElem?_set,List.length_set,List.getElem?_append,List.length_take,x_,y_]
    rw [Nat.min_eq_left (by omega)]
    by_cases h1 : i < a.val
    · simp [h1,show i < a.val+1 by omega,show ¬ b.val = i by omega,show ¬ a.val = i by omega]
    · by_cases h2 : i = a.val
      · subst h2
        by_cases h3 : b.val = a.val
        · simp [h3,show a.val < s.val.length by omega]
        · simp [h3,show a.val < s.val.length by omega]
      · rw [ite_eq_right (by omega),ite_eq_right h1,List.getElem?_eq_none (by simp; omega)]
  · rw [s2_]
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_drop,List.getElem?_set,List.length_set]
    simp [show ¬ b.val = b.val+1+i by omega,show ¬ a.val = b.val+1+i by omega]

private theorem keep_run {α} (d : Slice Bool) : ∀ (left : Nat) (rows : alloc.vec.Vec α) (k i : Std.Usize), rows.val.length - i.val = left → k.val ≤ i.val →
    ∃ r j, keep_loop rows d k i = ok (r,j) ∧ r.val.take j.val = rows.val.take k.val ++ survivors (rows.val.drop i.val) (d.val.drop i.val) := by
  intro left
  induction left with
  | zero =>
    intro rows k i all le
    refine ⟨rows,k,?_,by rw [List.drop_eq_nil_of_le (by omega)]; simp [survivors]⟩
    unfold keep_loop
    rw [loop.eq_def]
    simp only [keep_loop.body,show ¬ i < alloc.vec.Vec.len rows from by change ¬ i.val < (alloc.vec.Vec.len rows).val; simp; omega,ite_false,bind_ok]
  | succ left ih =>
    intro rows k i all le
    have h : i.val < rows.val.length := by omega
    have inside : i < alloc.vec.Vec.len rows := by change i.val < (alloc.vec.Vec.len rows).val; simpa using h
    have top : rows.val.length ≤ Std.Usize.max := rows.property
    by_cases more : i.val < d.val.length
    swap
    · have none_ : d.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      refine ⟨rows,k,?_,by rw [none_,survivors_nil,List.append_nil]⟩
      unfold keep_loop
      rw [loop.eq_def]
      simp only [keep_loop.body,inside,show ¬ i < Slice.len d from by change ¬ i.val < (Slice.len d).val; simp; omega,ite_true,ite_false,bind_ok]
    obtain ⟨b,get,b_⟩ := Straight.result (Slice.index_usize_spec d i more)
    obtain ⟨j,add,wadd,j_⟩ := Straight.plusSize i 1#usize (by change _+1 ≤ _; omega)
    have j_ : j.val = i.val + 1 := j_
    have cut : survivors (rows.val.drop i.val) (d.val.drop i.val) =
        if b then survivors (rows.val.drop j.val) (d.val.drop j.val) else rows.val[i.val] :: survivors (rows.val.drop j.val) (d.val.drop j.val) := by
      rw [List.drop_eq_getElem_cons h,List.drop_eq_getElem_cons more,survivors,j_,b_]; rfl
    rw [cut]
    have onward {rows1 k1 r e} (body : keep_loop.body d rows k i = ok (.cont (rows1,k1,j))) (go : keep_loop rows1 d k1 j = ok (r,e)) :
        keep_loop rows d k i = ok (r,e) := by
      unfold keep_loop at go ⊢
      rw [loop.eq_def]
      exact (Straight.pass body _).trans go
    cases b with
    | true =>
      obtain ⟨r,e,go,is⟩ := ih rows k j (by omega) (by omega)
      refine ⟨r,e,onward ?_ go,is⟩
      simp only [keep_loop.body,inside,show i < Slice.len d from by change i.val < (Slice.len d).val; simpa using more,ite_true,get,bind_ok,uncurry,add,wadd,lift]
    | false =>
      obtain ⟨s,swap,long,front,back⟩ := swapped rows.slice k i le h
      obtain ⟨k1,add1,wadd1,k1_⟩ := Straight.plusSize k 1#usize (by change _+1 ≤ _; omega)
      have k1_ : k1.val = k.val + 1 := k1_
      have long : s.val.length = rows.val.length := long
      obtain ⟨r,e,go,is⟩ := ih ⟨s⟩ k1 j (by change s.val.length - _ = _; omega) (by omega)
      refine ⟨r,e,onward ?_ go,?_⟩
      · simp only [keep_loop.body,inside,show i < Slice.len d from by change i.val < (Slice.len d).val; simpa using more,ite_true,get,bind_ok,uncurry,
          add,wadd,lift,Bool.false_eq_true,ite_false,alloc.vec.Vec.deref_mut,swap,add1,wadd1]
      · rw [is]
        change s.val.take k1.val ++ survivors (s.val.drop j.val) _ = _
        rw [k1_,front,j_,back]
        simp [j_]; rfl

/-- `keep` removes the dropped rows and keeps the order of the others. -/
theorem keep_exact {α} (rows : alloc.vec.Vec α) (d : Slice Bool) : ∃ r, keep rows d = ok r ∧ r.val = survivors rows.val d.val := by
  obtain ⟨r,j,run,is⟩ := keep_run d _ rows 0#usize 0#usize rfl (Nat.le_refl _)
  obtain ⟨w,cut,w_⟩ := Straight.result (alloc.vec.Vec.truncate_spec r j)
  exact ⟨w,by simp only [keep,run,bind_ok,uncurry,cut],by rw [w_,is]; simp⟩

private theorem renumber_run (d : Slice Bool) : ∀ (left : Nat) (l : alloc.vec.Vec (Option Std.Usize)) (n : Std.Usize), d.val.length - l.val.length = left → n.val ≤ l.val.length →
    l.val.length ≤ d.val.length → ∃ r, renumber_loop d l n = ok r ∧ r.val.map (·.map (·.val)) = l.val.map (·.map (·.val)) ++ places (d.val.drop l.val.length) n.val := by
  have top : d.val.length ≤ Std.Usize.max := d.property
  intro left
  induction left with
  | zero =>
    intro l n all le _
    refine ⟨l,?_,by rw [List.drop_eq_nil_of_le (by omega)]; simp [places]⟩
    unfold renumber_loop
    rw [loop.eq_def]
    simp only [renumber_loop.body,show ¬ alloc.vec.Vec.len l < Slice.len d from by change ¬ (alloc.vec.Vec.len l).val < (Slice.len d).val; simp; omega,ite_false,bind_ok]
  | succ left ih =>
    intro l n all le _
    have h : l.val.length < d.val.length := by omega
    have inside : alloc.vec.Vec.len l < Slice.len d := by change (alloc.vec.Vec.len l).val < (Slice.len d).val; simpa using h
    obtain ⟨b,get,b_⟩ := Straight.result (Slice.index_usize_spec d (alloc.vec.Vec.len l) (by change (alloc.vec.Vec.len l).val < d.val.length; simpa using h))
    have b_ : d.val[l.val.length] = b := by rw [b_]; simp; rfl
    rw [show d.val.drop l.val.length = b :: d.val.drop (l.val.length+1) from (List.drop_eq_getElem_cons h).trans (congrArg (· :: _) b_)]
    have onward {l1 n1 r} (body : renumber_loop.body d l n = ok (.cont (l1,n1))) (go : renumber_loop d l1 n1 = ok r) : renumber_loop d l n = ok r := by
      unfold renumber_loop at go ⊢
      rw [loop.eq_def]
      exact (Straight.pass body _).trans go
    cases b with
    | true =>
      obtain ⟨l1,push,l1_⟩ := Straight.result (alloc.vec.Vec.push_spec l none (by omega))
      have size : l1.val.length = l.val.length+1 := by rw [l1_]; simp
      obtain ⟨r,go,is⟩ := ih l1 n (by omega) (by omega) (by omega)
      refine ⟨r,onward (by simp only [renumber_loop.body,inside,ite_true,get,bind_ok,push]) go,?_⟩
      rw [is,size,l1_,places]; simp
    | false =>
      obtain ⟨l1,push,l1_⟩ := Straight.result (alloc.vec.Vec.push_spec l (some n) (by omega))
      have size : l1.val.length = l.val.length+1 := by rw [l1_]; simp
      obtain ⟨n1,add,wadd,n1_⟩ := Straight.plusSize n 1#usize (by change _+1 ≤ _; omega)
      have n1_ : n1.val = n.val+1 := n1_
      obtain ⟨r,go,is⟩ := ih l1 n1 (by omega) (by omega) (by omega)
      refine ⟨r,onward (by simp only [renumber_loop.body,inside,ite_true,get,bind_ok,push,Bool.false_eq_true,ite_false,add,wadd,lift]) go,?_⟩
      rw [is,size,l1_,places,n1_]; simp

theorem renumber_exact (d : Slice Bool) : ∃ r, renumber d = ok r ∧ r.val.map (·.map (·.val)) = places d.val 0 := by
  obtain ⟨r,run,is⟩ := renumber_run d _ (alloc.vec.Vec.with_capacity _ (Slice.len d)) 0#usize rfl (Nat.zero_le _) (Nat.zero_le _)
  exact ⟨r,run,by simpa [alloc.vec.Vec.with_capacity] using is⟩

private theorem aligned_from {α} : ∀ (l : List α) (d : List Bool) (n i : Nat), i < l.length → i < d.length →
    (places d n)[i]? = some (if d[i]? = some true then none else some (n + (survivors (l.take i) (d.take i)).length)) ∧
    (d[i]? = some false → (survivors l d)[(survivors (l.take i) (d.take i)).length]? = l[i]?)
  | [], _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h
  | x :: l, b :: d, n, 0, _, _ => by cases b <;> simp [places,survivors]
  | x :: l, b :: d, n, i+1, h1, h2 => by
    simp only [List.length_cons,Nat.add_lt_add_iff_right] at h1 h2
    cases b with
    | true => simpa [places,survivors] using aligned_from l d n i h1 h2
    | false =>
      obtain ⟨p,q⟩ := aligned_from l d (n+1) i h1 h2
      refine ⟨?_,by simpa [survivors] using q⟩
      simp only [places,List.getElem?_cons_succ,p,survivors,List.take_succ_cons,Bool.false_eq_true,ite_false,List.length_cons]
      congr 2; congr 1; omega

/-- An import's new number names the same dylib, and the same options, as before: at the place that `renumber` gives for a
row, `keep` leaves that row. A dropped row has no place. -/
theorem aligned {α} (rows : alloc.vec.Vec α) (d : Slice Bool) (same : rows.val.length = d.val.length) :
    ∃ r p, keep rows d = ok r ∧ renumber d = ok p ∧ ∀ i (h : i < rows.val.length), ∃ q, p.val[i]? = some q ∧
      (q = none ↔ d.val[i]? = some true) ∧ ∀ n ∈ q, r.val[n.val]? = some rows.val[i] := by
  obtain ⟨r,run1,r_⟩ := keep_exact rows d
  obtain ⟨p,run2,p_⟩ := renumber_exact d
  refine ⟨r,p,run1,run2,?_⟩
  intro i h
  obtain ⟨h1,h2⟩ := aligned_from rows.val d.val 0 i h (by omega)
  rw [← p_,List.getElem?_map] at h1
  obtain ⟨q,at_,q_⟩ := Option.map_eq_some_iff.mp h1
  have bit : d.val[i]? = some true ∨ d.val[i]? = some false := by
    rw [List.getElem?_eq_getElem (by omega)]; cases d.val[i]'(by omega) <;> simp
  refine ⟨q,at_,?_,?_⟩
  · rcases bit with b | b <;> simp [b] at q_ ⊢
    · exact q_
    · rintro rfl; simp at q_
  · rintro n rfl
    rcases bit with b | b <;> simp [b] at q_
    rw [r_,q_,h2 b,List.getElem?_eq_getElem h]

#print axioms drops_exact
#print axioms keep_exact
#print axioms renumber_exact
#print axioms aligned

end MachoDylibKeep
