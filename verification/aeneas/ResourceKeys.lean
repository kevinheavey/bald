import ResourceDirs
import ParLaws

/-! The order in which Bald's merge sorts resources: strings by their units, then numbers. It is total, and equal keys are the same resource. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_resource_values
open ResourceStore ResourceSteps ResourceDirs
namespace ResourceKeys
set_option linter.unusedSimpArgs false

/-- What the answer of a comparison tells. -/
def Says {α : Type} [LT α] (o : Ordering) (a b : α) : Prop := match o with | .lt => a < b | .eq => a = b | .gt => b < a

theorem says_cons {o : Ordering} {x : α} {a b : List α} [LinearOrder α] (h : Says o a b) : Says o (x :: a) (x :: b) := by
  cases o <;> simp only [Says] at h ⊢
  · exact List.cons_lt_cons_iff.mpr (.inr ⟨rfl,h⟩)
  · rw [h]
  · exact List.cons_lt_cons_iff.mpr (.inr ⟨rfl,h⟩)

/-- A name as a place in the order. -/
def rank : names.Name → List Nat
  | .String cs => 0 :: cs.val.map (·.val)
  | .Id id => [1,id.val]

theorem rank_inj {a b : names.Name} (h : rank a = rank b) : a = b := by
  cases a <;> cases b <;> simp [rank] at h
  · rename_i x y
    have : x.val = y.val := List.map_injective_iff.mpr (fun _ _ e => by scalar_tac) h
    rw [names.Name.String.injEq]
    exact alloc.vec.Vec.ext _ _ this
  · rename_i x y
    rw [names.Name.Id.injEq]
    scalar_tac

theorem numbers_says (a b : Std.Usize) : ∃ o, merge.numbers a b = ok o ∧ Says o a.val b.val := by
  unfold merge.numbers
  by_cases lt : a.val < b.val
  · exact ⟨.lt,by simp [lt],lt⟩
  · by_cases eq : a = b
    · subst eq; exact ⟨.eq,by simp,rfl⟩
    · refine ⟨.gt,?_,?_⟩
      · rw [ite_eq_right (by scalar_tac),ite_eq_right eq]
      · change b.val < a.val; scalar_tac

private theorem units_loop (a b : Slice Std.U16) (n : Nat) : ∀ i : Std.Usize, a.val.length-i.val = n → i.val ≤ a.val.length → i.val ≤ b.val.length →
    ∃ o, merge.units_loop a b i = ok o ∧ Says o ((a.val.drop i.val).map (·.val)) ((b.val.drop i.val).map (·.val)) := by
  induction n with
  | zero =>
    intro i left la lb
    obtain ⟨o,run,tells⟩ := numbers_says a.len b.len
    refine ⟨o,?_,?_⟩
    · unfold merge.units_loop
      rw [loop]
      simp only [merge.units_loop.body]
      rw [ite_eq_right (by simp only [Slice.len_val,Slice.length,UScalar.lt_equiv]; omega),run]
      simp only [bind_ok]
    · simp only [Slice.len_val,Slice.length] at tells
      rw [List.drop_eq_nil_of_le (by omega)]
      cases o with
      | lt =>
        change a.val.length < b.val.length at tells
        rw [List.drop_eq_getElem_cons (by omega)]
        exact List.nil_lt_cons _ _
      | eq =>
        change a.val.length = b.val.length at tells
        rw [List.drop_eq_nil_of_le (by omega)]
        rfl
      | gt => change b.val.length < a.val.length at tells; omega
  | succ n ih =>
    intro i left la lb
    have more : i.val < a.val.length := by omega
    unfold merge.units_loop
    rw [loop]
    simp only [merge.units_loop.body]
    rw [ite_eq_left (by simp only [Slice.len_val,Slice.length,UScalar.lt_equiv]; omega)]
    by_cases inb : i.val < b.val.length
    · rw [ite_eq_left (by simp only [Slice.len_val,Slice.length,UScalar.lt_equiv]; omega)]
      have ra : Slice.index_usize a i = ok a.val[i.val] := by unfold Slice.index_usize; simp [List.getElem?_eq_getElem more]
      have rb : Slice.index_usize b i = ok b.val[i.val] := by unfold Slice.index_usize; simp [List.getElem?_eq_getElem inb]
      simp only [ra,rb,bind_ok]
      rw [List.drop_eq_getElem_cons more,List.drop_eq_getElem_cons inb,List.map_cons,List.map_cons]
      by_cases eq : a.val[i.val] = b.val[i.val]
      · simp only [eq,bne_self_eq_false,Bool.false_eq_true,ite_false]
        obtain ⟨j,add,wadd,is⟩ := Straight.plusSize i 1#usize (by have := a.property; scalar_tac)
        simp only [add,wadd,lift,bind_ok]
        have is : j.val = i.val+1 := by simpa using is
        obtain ⟨o,run,tells⟩ := ih j (by omega) (by omega) (by omega)
        refine ⟨o,by unfold merge.units_loop at run; simpa only [merge.units_loop.body,lift,bind_ok] using run,?_⟩
        rw [is] at tells
        exact says_cons tells
      · have ne : a.val[i.val].val ≠ b.val[i.val].val := fun h => eq (by scalar_tac)
        rw [ite_eq_left (by simpa using eq)]
        by_cases lt : a.val[i.val].val < b.val[i.val].val
        · exact ⟨.lt,by rw [ite_eq_left (by scalar_tac)]; simp only [bind_ok],List.cons_lt_cons_iff.mpr (.inl lt)⟩
        · exact ⟨.gt,by rw [ite_eq_right (by scalar_tac)]; simp only [bind_ok],List.cons_lt_cons_iff.mpr (.inl (by omega))⟩
    · rw [ite_eq_right (by simp only [Slice.len_val,Slice.length,UScalar.lt_equiv]; omega)]
      obtain ⟨o,run,tells⟩ := numbers_says a.len b.len
      refine ⟨o,by simp only [run,bind_ok],?_⟩
      simp only [Slice.len_val,Slice.length] at tells
      rw [show b.val.drop i.val = [] from List.drop_eq_nil_of_le (by omega),List.drop_eq_getElem_cons more]
      cases o with
      | lt => change a.val.length < b.val.length at tells; omega
      | eq => change a.val.length = b.val.length at tells; omega
      | gt => exact List.nil_lt_cons _ _

theorem by_name_says (a b : names.Name) : ∃ o, merge.by_name a b = ok o ∧ Says o (rank a) (rank b) := by
  unfold merge.by_name
  cases a with
  | String x =>
    cases b with
    | String y =>
      obtain ⟨o,run,tells⟩ := units_loop x.deref y.deref _ 0#usize rfl (by simp) (by simp)
      exact ⟨o,run,says_cons (by simpa [alloc.vec.Vec.deref] using tells)⟩
    | Id y => exact ⟨.lt,rfl,List.cons_lt_cons_iff.mpr (.inl (by decide))⟩
  | Id x =>
    cases b with
    | String y => exact ⟨.gt,rfl,List.cons_lt_cons_iff.mpr (.inl (by decide))⟩
    | Id y =>
      obtain ⟨o,run,tells⟩ := numbers_says (UScalar.cast .Usize x) (UScalar.cast .Usize y)
      refine ⟨o,by simpa only [lift,bind_ok] using run,says_cons ?_⟩
      have ex : (UScalar.cast .Usize x).val = x.val := by simp
      have ey : (UScalar.cast .Usize y).val = y.val := by simp
      rw [ex,ey] at tells
      cases o <;> simp only [Says] at tells ⊢
      · exact List.cons_lt_cons_iff.mpr (.inl tells)
      · rw [tells]
      · exact List.cons_lt_cons_iff.mpr (.inl tells)

/-- Type, name and language. -/
def key (p : merge.Piece) : List (List Nat) := [rank p.typ,rank p.name,[p.language.val]]

theorem key_inj {p q : merge.Piece} (h : key p = key q) : p.typ = q.typ ∧ p.name = q.name ∧ p.language = q.language := by
  simp only [key,List.cons.injEq,and_true] at h
  exact ⟨rank_inj h.1,rank_inj h.2.1,by have := h.2.2; scalar_tac⟩

theorem by_key_says (p q : merge.Piece) : ∃ o, merge.by_key p q = ok o ∧ Says o (key p) (key q) := by
  unfold merge.by_key key
  obtain ⟨o,run,tells⟩ := by_name_says p.typ q.typ
  simp only [run,bind_ok]
  cases o with
  | lt => exact ⟨.lt,rfl,List.cons_lt_cons_iff.mpr (.inl tells)⟩
  | gt => exact ⟨.gt,rfl,List.cons_lt_cons_iff.mpr (.inl tells)⟩
  | eq =>
    rw [show rank p.typ = rank q.typ from tells]
    obtain ⟨o,run,tells⟩ := by_name_says p.name q.name
    simp only [run,bind_ok]
    cases o with
    | lt => exact ⟨.lt,rfl,says_cons (o := .lt) (List.cons_lt_cons_iff.mpr (.inl tells))⟩
    | gt => exact ⟨.gt,rfl,says_cons (o := .gt) (List.cons_lt_cons_iff.mpr (.inl tells))⟩
    | eq =>
      rw [show rank p.name = rank q.name from tells]
      obtain ⟨o,run,tells⟩ := numbers_says (UScalar.cast .Usize p.language) (UScalar.cast .Usize q.language)
      refine ⟨o,by simpa only [lift,bind_ok] using run,says_cons (says_cons ?_)⟩
      have ex : (UScalar.cast .Usize p.language).val = p.language.val := by simp
      have ey : (UScalar.cast .Usize q.language).val = q.language.val := by simp
      rw [ex,ey] at tells
      cases o <;> simp only [Says] at tells ⊢
      · exact List.cons_lt_cons_iff.mpr (.inl (List.cons_lt_cons_iff.mpr (.inl tells)))
      · rw [tells]
      · exact List.cons_lt_cons_iff.mpr (.inl (List.cons_lt_cons_iff.mpr (.inl tells)))

/-- The key of the piece at `i`. -/
def keyAt (pieces : List merge.Piece) (i : Std.Usize) : List (List Nat) := ((pieces[i.val]?).map key).getD []

theorem order_sorts {pieces : Slice merge.Piece} {s : Slice Std.Usize} (inside : ∀ i ∈ s.val, i.val < pieces.val.length) :
    ∃ out, alloc.slice.Slice.sort_by merge.merge.closure.Insts.CoreOpsFunctionFnMutPairShared4UsizeShared5UsizeOrdering s pieces = ok out ∧
      out.val.Perm s.val ∧ out.val.Pairwise fun i j => keyAt pieces.val i ≤ keyAt pieces.val j := by
  have o : bald_par.sort.Order (fun a b : Std.Usize => do
      let (o,_) ← merge.merge.closure.Insts.CoreOpsFunctionFnMutPairShared4UsizeShared5UsizeOrdering.call_mut pieces (a,b); ok o) s.val
      fun i j => decide (keyAt pieces.val i < keyAt pieces.val j) := by
    refine ⟨fun i hi j hj => ?_,fun _ _ _ _ => ?_,fun _ _ _ _ _ _ => ?_⟩
    · have li := inside i hi
      have lj := inside j hj
      obtain ⟨o,run,tells⟩ := by_key_says pieces.val[i.val] pieces.val[j.val]
      have ri : Slice.index_usize pieces i = ok pieces.val[i.val] := by unfold Slice.index_usize; simp [List.getElem?_eq_getElem li]
      have rj : Slice.index_usize pieces j = ok pieces.val[j.val] := by unfold Slice.index_usize; simp [List.getElem?_eq_getElem lj]
      refine ⟨o,?_,?_⟩
      · simp only [merge.merge.closure.Insts.CoreOpsFunctionFnMutPairShared4UsizeShared5UsizeOrdering.call_mut,ri,rj,run,bind_ok,uncurry_apply_pair]
      · rw [decide_eq_true_iff]
        simp only [keyAt,List.getElem?_eq_getElem li,List.getElem?_eq_getElem lj,Option.map_some,Option.getD_some]
        cases o <;> simp only [Says] at tells
        · simpa using tells
        · simp [tells]
        · simpa using tells.le
    · simp only [decide_eq_true_iff,decide_eq_false_iff_not]; exact fun h => not_lt.mpr h.le
    · simp only [decide_eq_false_iff_not,not_lt]; exact fun h k => le_trans h k
  obtain ⟨out,run,is⟩ := ParLaws.stable_ok o
  refine ⟨out,run,is ▸ List.mergeSort_perm _ _,?_⟩
  rw [is]
  refine (ParLaws.mergeSort_ordered o.2.1 o.2.2).imp fun h => ?_
  simpa using h

#print axioms by_key_says
#print axioms order_sorts
end ResourceKeys
