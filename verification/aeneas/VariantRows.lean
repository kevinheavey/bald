import VariantSafety

/-! Derive the observable entries from the permitted append and write.
The selected class and the exact new length determine every slot except
the old entries that must remain byte-for-byte untouched. -/
open Aeneas Aeneas.Std Result variants
namespace Wasm.Signature

def extended (xs : Rows) (e : Entry) (u : Update) :=
  if u.append then xs ++ [e] else xs

def after (xs : Rows) (e : Entry) (u : Update) :=
  match u.rewrite with
  | none => extended xs e u
  | some (i,r) => (extended xs e u).set i.val r

variable {xs : Rows} {e s : Entry} {u : Update}

theorem extended_len (xs : Rows) (e : Entry) (u : Update) :
    (extended xs e u).length = count xs u := by
  simp only [extended,count]
  split <;> simp

theorem after_len (xs : Rows) (e : Entry) (u : Update) :
    (after xs e u).length = count xs u := by
  unfold after
  split <;> simp [extended_len]

theorem old_slot (e : Entry) (u : Update) {j : Nat} (old : j < xs.length) :
    (extended xs e u)[j]? = xs[j]? := by
  unfold extended
  split
  · exact List.getElem?_append_left old
  · rfl

theorem Safe.target (h : Safe xs e u s) {j : Slot} {entry : Entry}
    (edit : u.rewrite = some (j,entry)) :
    j = u.primary ∧ entry = s ∧ j.val < xs.length ∧
      ∃ p, xs[j.val]? = some p ∧
        (p.1 ≠ entry.1 → xs.length = 1 ∧ retained p.2 = false ∧
          u.append = false ∧ Missing xs entry.1) := by
  rcases h.current with ⟨_,_,no,_⟩|⟨p,old,op,allowed⟩
  · rw [no] at edit; contradiction
  rcases op with ⟨no,_⟩|yes
  · rw [no] at edit; contradiction
  rw [yes] at edit
  cases edit
  exact ⟨rfl,rfl,(List.getElem?_eq_some_iff.mp old).choose,p,old,allowed.resolve_left⟩

theorem Safe.other (h : Safe xs e u s) {j : Nat} (ne : j ≠ u.primary.val) :
    (after xs e u)[j]? = (extended xs e u)[j]? := by
  unfold after
  split
  · rfl
  · rename_i k v edit
    rw [List.getElem?_set, (h.target edit).1,ite_eq_right (Ne.symm ne)]

theorem Safe.leader (h : Safe xs e u s) :
    head (after xs e u) u.primary = some s := by
  unfold head after
  rcases h.current with ⟨last,app,no,eq⟩|⟨p,old,op,_⟩
  · simp [no,extended,app,last,eq]
  · have lt := (List.getElem?_eq_some_iff.mp old).choose
    rcases op with ⟨no,eq⟩|yes
    · rw [no,eq]
      exact (old_slot e u lt).trans old
    · rw [yes]
      have bound : u.primary.val < (extended xs e u).length := by
        rw [extended_len,count]; omega
      simp [bound]

theorem Safe.new_slot (h : Safe xs e u s) :
    (after xs e u)[xs.length]? = if u.append then some e else none := by
  by_cases eq : xs.length = u.primary.val
  · rw [eq]
    have yes : u.append = true ∧ s = e := by
      rcases h.current with ⟨_,app,_,same⟩|⟨p,old,_⟩
      · exact ⟨app,same⟩
      · rw [← eq,List.getElem?_eq_none le_rfl] at old
        contradiction
    rw [ite_eq_left yes.1]
    exact h.leader.trans (congrArg some yes.2)
  · rw [h.other eq]
    unfold extended
    split <;> simp

end Wasm.Signature
