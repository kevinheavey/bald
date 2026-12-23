import LinkReferenceDynamicBinding
import LinkReferenceDynamicCompare

namespace LinkReference.Dynamic.Compare
open Relr.Dynamic

variable {j : Job} {b : ByteArray} {g : Group j b} {r : Reference} {v : Nat}

/-- The same instruction reads succeed with identical bytes in the
initial file mapping and after any sequence of loader writes. -/
theorem fetchObjectAfter {src : Source} {files : List Source} (g : Loaded src files) {o : Dso} (mem : o ∈ g.objects) (history : List Request) :
    fetch o (g.after o history).mem = fetch o o.mem := by
  have valid := (((Lazy.group_sound g).2.2 o mem).2.2.2.2 history).1
  funext p n
  unfold fetch
  by_cases away : ∀ r ∈ o.rs, r.site+8 ≤ p ∨ p+n ≤ r.site
  · have eq : Relr.Store.read (g.after o history).mem p n =
        Relr.Store.read o.mem p n := by
      apply List.map_congr_left
      intro i hi
      have lt := List.mem_range.mp hi
      apply valid.outside
      intro r hr
      have h := away r hr
      omega
    rw [eq]
  · simp only [dite_eq_right away]

theorem fetchAfter (g : Group j b) (history : List Request) :
    fetch g.main (g.after g.main history).mem = fetch g.main g.main.mem :=
  fetchObjectAfter g (rootInScope g) history

def Invokes (g : Group j b) (r : Reference) (v : Nat) :=
  ∃ base p s, Request.mk p (.jump s) ∈ g.main.rs ∧ ∀ history,
    let code := fetch g.main (g.after g.main history).mem
    caller j g.main code = .ok base ∧ trace j g.main code base r = .ok (p,s) ∧
      (Lazy.invoke policy (scopeOf g.objects) g.main (g.after g.main history)
        ⟨p,.jump s⟩).1 = some v

private theorem invokes {values : List Nat} {i : Nat} (ok : observe g = .ok values)
    (row : j.calls[i]? = some r) (found : values[i]? = some v) : Invokes g r v := by
  unfold observe at ok
  obtain ⟨base,code,ok⟩ := Dir.bound ok
  obtain ⟨x,hx,eval⟩ := (Dir.mapped ok).2 i r row
  rw [found] at hx
  cases hx
  unfold target at eval
  obtain ⟨⟨p,s⟩,path,eval⟩ := Dir.bound eval
  dsimp only at eval
  obtain ⟨_,mem,eval⟩ := Dir.bound eval
  have h : Request.mk p (.jump s) ∈ g.main.rs := by
    unfold Relr.Elf.need at mem
    split at mem
    · exact of_decide_eq_true (by assumption)
    · contradiction
  split at eval
  · rename_i dest resolved
    cases eval
    refine ⟨base,p,s,h,fun history => ?_⟩
    rw [fetchAfter g history]
    refine ⟨code,path,?_⟩
    have call := (((Lazy.group_sound g).2.2 g.main (rootInScope g)).2.2.2.2 history).2 p s h
    have eq : resolveWith policy.dynamicWeak (scopeOf g.objects) s = some dest := resolved
    rw [eq] at call
    exact call
  · contradiction

/-- The layouts, PLT indices and prior histories need not agree. For
each input call the decoded requests dispatch to the same address in
the common model of library biases. -/
theorem sameTarget (a : Agreement j b observe) {i : Nat} (row : j.calls[i]? = some r) :
    ∃ v, Invokes a.left r v ∧ Invokes a.right r v := by
  have ok := a.lean
  unfold observe at ok
  obtain ⟨_,_,mapped⟩ := Dir.bound ok
  obtain ⟨v,hv,_⟩ := (Dir.mapped mapped).2 _ _ row
  exact ⟨v,invokes a.lean row hv,invokes a.alternate row hv⟩

end LinkReference.Dynamic.Compare
