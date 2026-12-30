import ArgsPe
import LiteralText

/-! The header settings that lld-link's `/NAME[:NO]` switches replace. -/
open Aeneas Aeneas.Std Result bald_args_pe
namespace PeProtection
set_option linter.unusedSimpArgs false

/-- The header with the setting of a name, in lower case, replaced. -/
def table (h : HeaderArgs) (on : Bool) : List (Str × HeaderArgs) :=
  [(toStr "highentropyva",{h with high_entropy_va := on}),(toStr "allowbind",{h with allow_bind := on}),
   (toStr "allowisolation",{h with allow_isolation := on}),(toStr "appcontainer",{h with app_container := on}),
   (toStr "integritycheck",{h with integrity_check := on})]

/-- Storing through the borrow of a named setting replaces that one and keeps the others. -/
theorem choice_exact (h : HeaderArgs) (on : Bool) (word : Str) (after : HeaderArgs) (named : (word,after) ∈ table h on) :
    ∃ old back, HeaderArgs.choice h word = ok (some old,back) ∧ back (some on) = after := by
  simp only [table,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at named
  rcases named with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> unfold HeaderArgs.choice <;>
    simp [LiteralText.toStr_inj]

/-- Any other name is left to other options. -/
theorem choice_other (h : HeaderArgs) (word : Str) (other : ∀ row ∈ table h true, word ≠ row.1) :
    ∃ back, HeaderArgs.choice h word = ok (none,back) := by
  simp only [table,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at other
  unfold HeaderArgs.choice
  simp [other]

theorem choice_example (h : HeaderArgs) : ∃ old back, HeaderArgs.choice h (toStr "appcontainer") = ok (some old,back) ∧
    back (some true) = {h with app_container := true} :=
  choice_exact h true _ _ (by simp [table])

theorem other_example (h : HeaderArgs) : ∃ back, HeaderArgs.choice h (toStr "driver") = ok (none,back) :=
  choice_other h _ (by simp [table,LiteralText.toStr_inj])

#print axioms choice_exact
#print axioms choice_other
#print axioms choice_example
#print axioms other_example
end PeProtection
