import Straight
import WasmCompress

/-! A table whose rows have their own lengths, kept in one list of entries. -/
open Aeneas Aeneas.Std Result
open bald_wasm_compress.bald_ragged_table
namespace WasmRaggedRows
set_option linter.unusedSimpArgs false

variable {α : Type}

/-- The entry at a row and a column. -/
def entry (t : RaggedTable α) (r c : Nat) : Option α :=
  match t.starts.val[r]?, t.starts.val[r+1]? with
  | some i, some j => if c < j.val-i.val then t.entries.val[i.val+c]? else none
  | _, _ => none

/-- Each row starts where the one before it ends, inside the entries. -/
def Good (t : RaggedTable α) : Prop := t.starts.val.Pairwise (fun a b => a.val ≤ b.val) ∧ ∀ s ∈ t.starts.val, s.val ≤ t.entries.val.length

private theorem ordered {t : RaggedTable α} (good : Good t) {r s : Nat} {i j : Std.Usize} (h : r ≤ s) (hi : t.starts.val[r]? = some i) (hj : t.starts.val[s]? = some j) :
    i.val ≤ j.val := by
  obtain ⟨h1,rfl⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨h2,rfl⟩ := List.getElem?_eq_some_iff.mp hj
  rcases Nat.eq_or_lt_of_le h with rfl | h
  · exact Nat.le_refl _
  · exact List.pairwise_iff_getElem.mp good.1 r s h1 h2 h

theorem count (t : RaggedTable α) : ∃ n, RaggedTable.row_count t = ok n ∧ n.val = t.starts.val.length - 1 := by
  refine ⟨_,rfl,?_⟩
  have small := (Slice.len t.starts).hBounds
  have len : (Slice.len t.starts).val = t.starts.val.length := by simp
  simp only [core.num.Usize.saturating_sub,UScalar.saturating_sub,UScalar.val,UScalar.ofNat]
  have one : (1#usize : Std.Usize).bv.toNat = 1 := rfl
  have len : (Slice.len t.starts).bv.toNat = t.starts.val.length := len
  rw [BitVec.toNat_ofNat,one,len]
  exact Nat.mod_eq_of_lt (by rw [← len]; have := (Slice.len t.starts).bv.isLt; omega)

/-- A row that the table has: its place, and what reading and lending it do. -/
theorem lend {t : RaggedTable α} (good : Good t) (r : Std.Usize) (h : r.val+1 < t.starts.val.length) :
    ∃ s back, RaggedTable.row t r = ok s ∧ RaggedTable.row_mut t r = ok (s,back) ∧ (∀ c, s.val[c]? = entry t r.val c) ∧
      ∀ s' : Slice α, s'.val.length = s.val.length → Good (back s') ∧ (back s').starts = t.starts ∧
        ∀ q c, entry (back s') q c = if q = r.val then s'.val[c]? else entry t q c := by
  obtain ⟨x,get1,x_⟩ := Straight.result (Slice.index_usize_spec t.starts r (by change r.val < t.starts.val.length; omega))
  have top : t.starts.val.length ≤ Std.Usize.max := t.starts.property
  obtain ⟨q,add,wadd,q_⟩ := Straight.plusSize r 1#usize (by change _+1 ≤ _; omega)
  have q_ : q.val = r.val+1 := q_
  obtain ⟨y,get2,y_⟩ := Straight.result (Slice.index_usize_spec t.starts q (by change q.val < t.starts.val.length; omega))
  have hx : t.starts.val[r.val]? = some x := by rw [x_]; exact List.getElem?_eq_getElem _
  have hy : t.starts.val[r.val+1]? = some y := by rw [y_,← q_]; exact List.getElem?_eq_getElem _
  have order : x.val ≤ y.val := ordered good (Nat.le_succ _) hx hy
  have inside : y.val ≤ t.entries.val.length := good.2 y (List.mem_of_getElem? hy)
  obtain ⟨s,cut1,s_,len⟩ := Straight.result (alloc.vec.Vec.index_Range_spec t.entries ⟨x,y⟩ order inside)
  obtain ⟨⟨s2,back⟩,cut2,s2_,_,put⟩ := Straight.result (alloc.vec.Vec.index_mut_Range_spec t.entries ⟨x,y⟩ order inside)
  have s_ : s.val = t.entries.val.slice x.val y.val := s_
  have same : s2 = s := Slice.eq_iff .. |>.mpr (s2_.trans s_.symm)
  subst same
  have long : s2.val.length = y.val-x.val := len
  refine ⟨s2,fun s' => { t with entries := back s' },?_,?_,?_,?_⟩
  · simp only [RaggedTable.row,get1,add,wadd,lift,get2,bind_ok]; exact cut1
  · simp only [RaggedTable.row_mut,get1,add,wadd,lift,get2,bind_ok,cut2,uncurry]
  · intro c
    rw [entry,hx,hy,s_,List.slice]
    simp only [List.getElem?_take,List.getElem?_drop]
  · intro s' size
    have back_ : (back s').val = t.entries.val.take x.val ++ s'.val ++ t.entries.val.drop y.val := by
      rw [put]
      change (t.entries.slice.setSlice! x.val s'.val).val = _
      rw [Slice.setSlice!_val]
      have fits : min s'.val.length (t.entries.val.length-x.val) = s'.val.length := by omega
      change t.entries.val.setSlice! x.val s'.val = _
      simp only [List.setSlice!,fits,List.take_length]
      congr 2; omega
    have total : (back s').val.length = t.entries.val.length := by
      rw [back_]; simp only [List.length_append,List.length_take,List.length_drop]; omega
    refine ⟨⟨good.1,fun s m => by change _ ≤ (back s').val.length; rw [total]; exact good.2 s m⟩,rfl,?_⟩
    intro q c
    by_cases here_ : q = r.val
    · subst here_
      rw [ite_eq_left rfl,entry]
      change (match t.starts.val[r.val]?, t.starts.val[r.val+1]? with | some i, some j => if c < j.val-i.val then (back s').val[i.val+c]? else none | _, _ => none) = _
      rw [hx,hy,back_]
      have front : (t.entries.val.take x.val).length = x.val := by rw [List.length_take]; omega
      by_cases less : c < y.val-x.val
      · simp only [less,ite_true]
        rw [List.append_assoc,List.getElem?_append_right (by omega),front,Nat.add_sub_cancel_left,List.getElem?_append_left (by omega)]
      · simp only [less,ite_false]
        rw [List.getElem?_eq_none (by omega)]
    · rw [ite_eq_right here_,entry,entry]
      change (match t.starts.val[q]?, t.starts.val[q+1]? with | some i, some j => if c < j.val-i.val then (back s').val[i.val+c]? else none | _, _ => none) = _
      cases hi : t.starts.val[q]? with
      | none => rfl
      | some i =>
        cases hj : t.starts.val[q+1]? with
        | none => rfl
        | some j =>
          by_cases less : c < j.val-i.val
          swap
          · simp only [less,ite_false]
          simp only [less,ite_true]
          have front : (t.entries.val.take x.val).length = x.val := by rw [List.length_take]; omega
          rcases Nat.lt_or_gt_of_ne here_ with before | after
          · have := ordered good before hj hx
            rw [back_,List.append_assoc,List.getElem?_append_left (by omega),List.getElem?_take,ite_eq_left (by omega)]
          · have := ordered good after hy hi
            rw [back_,List.getElem?_append_right (by rw [List.length_append]; omega),List.getElem?_drop]
            congr 1; rw [List.length_append]; omega

theorem get_row {t : RaggedTable α} (good : Good t) (r : Std.Usize) : ∃ o, RaggedTable.get t r = ok o ∧
    ∀ c, (o.bind fun s => s.val[c]?) = entry t r.val c := by
  obtain ⟨n,count_,n_⟩ := count t
  by_cases h : r.val+1 < t.starts.val.length
  · obtain ⟨s,_,run,_,s_,_⟩ := lend good r h
    refine ⟨some s,?_,s_⟩
    simp only [RaggedTable.get,count_,bind_ok,show r < n from by change r.val < n.val; omega,ite_true,run]
  · refine ⟨none,?_,?_⟩
    · simp only [RaggedTable.get,count_,bind_ok,show ¬ r < n from by change ¬ r.val < n.val; omega,ite_false]
    · intro c
      rw [entry,List.getElem?_eq_none (i := r.val+1) (by omega)]
      cases t.starts.val[r.val]? <;> rfl

/-- `get_mut` lends the same row as `get`, and gives back a table that differs only there. -/
theorem get_mut_row {t : RaggedTable α} (good : Good t) (r : Std.Usize) : ∃ o back, RaggedTable.get_mut t r = ok (o,back) ∧
    (∀ c, (o.bind fun s => s.val[c]?) = entry t r.val c) ∧ (∀ o', o = none → back o' = t) ∧
    ∀ s ∈ o, ∀ s' : Slice α, s'.val.length = s.val.length → Good (back (some s')) ∧ (back (some s')).starts = t.starts ∧
      ∀ q c, entry (back (some s')) q c = if q = r.val then s'.val[c]? else entry t q c := by
  obtain ⟨n,count_,n_⟩ := count t
  by_cases h : r.val+1 < t.starts.val.length
  · obtain ⟨s,back,_,run,s_,put⟩ := lend good r h
    refine ⟨some s,_,by simp only [RaggedTable.get_mut,count_,bind_ok,show r < n from by change r.val < n.val; omega,ite_true,run,uncurry]; rfl,s_,by simp,?_⟩
    intro s0 m s' size
    obtain rfl : s = s0 := Option.some.inj m
    exact put s' size
  · refine ⟨none,_,by simp only [RaggedTable.get_mut,count_,bind_ok,show ¬ r < n from by change ¬ r.val < n.val; omega,ite_false],?_,fun _ _ => rfl,by simp⟩
    intro c
    rw [entry,List.getElem?_eq_none (i := r.val+1) (by omega)]
    cases t.starts.val[r.val]? <;> rfl

end WasmRaggedRows
