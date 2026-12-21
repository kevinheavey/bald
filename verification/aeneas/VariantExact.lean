import VariantInvariant

/-! Describe the entire output without using a position or update record.
Keep one entry when there is only one class. Otherwise replace by class
in the extended list, in which each key occurs at most once. -/
open Aeneas Aeneas.Std Result variants
namespace Wasm.Signature

def revise (xs : Rows) (s : Entry) :=
  if xs.length = 1 then [s] else xs.map fun e => if e.1 = s.1 then s else e

variable {xs : Rows} {i : Slot} {e s : Entry} {u : Update}

theorem Safe.same_key (h : Safe xs e u s) (many : (extended xs e u).length ≠ 1) :
    ∃ p, (extended xs e u)[u.primary.val]? = some p ∧ p.1 = s.1 := by
  rcases h.current with ⟨last,app,_,rfl⟩|⟨p,found,_,rule⟩
  · exact ⟨s,by simp [extended,app,last],rfl⟩
  · have lt := (List.getElem?_eq_some_iff.mp found).choose
    refine ⟨p,(old_slot e u lt).trans found,rule.resolve_right ?_⟩
    rintro ⟨one,_,no,_⟩
    exact many (by simp [extended,no,one])

theorem Safe.exact (h : Safe xs e u s) (v : Valid xs i) :
    after xs e u = revise (extended xs e u) s := by
  unfold revise
  split
  · rename_i one
    have len : (after xs e u).length = 1 := by rw [after_len,← extended_len _ e]; exact one
    have mem := List.mem_of_getElem? h.leader
    obtain ⟨a,eq⟩ := List.length_eq_one_iff.mp len
    rw [eq,List.mem_singleton] at mem
    rw [eq,mem]
  · rename_i many
    obtain ⟨p,old,same⟩ := h.same_key many
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_map]
    by_cases eq : j = u.primary.val
    · subst j
      rw [old,Option.map_some,ite_eq_left same]
      exact h.leader
    rw [h.other eq]
    cases get : (extended xs e u)[j]? with
    | none => rfl
    | some y =>
      have ne : y.1 ≠ s.1 := by
        intro same'
        obtain ⟨lj,eqj⟩ := List.getElem?_eq_some_iff.mp get
        obtain ⟨lp,eqp⟩ := List.getElem?_eq_some_iff.mp old
        apply eq
        apply ((h.extendKeys v).getElem_inj_iff (hi := by simpa using lj) (hj := by simpa using lp)).mp
        simp only [List.getElem_map,eqj,eqp,same,same']
      rw [Option.map_some,ite_eq_right ne]

#print axioms Safe.exact

end Wasm.Signature
