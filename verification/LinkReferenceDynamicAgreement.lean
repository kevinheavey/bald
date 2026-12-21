import LinkReferenceDynamicBinding
import LinkReferenceDynamicCompare

namespace LinkReference.Dynamic.Compare
open Relr.Dynamic

variable {j : Job} {b : ByteArray} {g : Group j b} {r : Reference} {v : Nat}

def Invokes (g : Group j b) (r : Reference) (v : Nat) :=
  ∃ base p s, caller j g.main = .ok base ∧ trace j g.main base r = .ok (p,s) ∧
    Request.mk p (.jump s) ∈ g.main.rs ∧ ∀ history,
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
    refine ⟨base,p,s,code,path,h,fun history => ?_⟩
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
