import LinkReferenceScriptProvide

/-! An installed default must have a real demand and lack a selected
definition. Selection includes command roots and weak input references. -/
namespace LinkReference.ScriptProvide
open LinkObjects LinkResolve Relr.Dynamic Packing

def Demand (i : Input) (cs : List Script.Command) (name : String) : Prop :=
  (∃ o ∈ select i, ∃ r ∈ o.refs, r.key = symbolKey name) ∨
  (∃ c ∈ cs, ∃ t ∈ ScriptLayout.expressions c, name ∈ ScriptLayout.references true t)

theorem active_iff (i : Input) (cs : List Script.Command) (fs : List Fragment) (n : String) :
    n ∈ candidates i cs fs ↔ n ∈ offers fs ∧ lookup i (symbolKey n) = none ∧ Demand i cs n := by
  simp [candidates,requested,Demand]

theorem surveyed {ctx : Context} {active : List String} {t : Trial}
    (ok : ctx.trial active = .ok t) :
    t.options.script = (render ctx.base ctx.fragments active).script ∧
    t.options.script.bind Script.script = some t.commands ∧
    ctx.inspect (ScriptSymbols.supply t.options ctx.permanent) = .ok t.snapshot := by
  rw [Context.trial] at ok
  dsimp only at ok
  split at ok
  · rename_i cs parsed
    split at ok
    · obtain ⟨_,opts,ok⟩ := bind_read ok
      cases opts
      obtain ⟨_,seen,ok⟩ := bind_read ok
      cases ok
      exact ⟨rfl,parsed,seen⟩
    · obtain ⟨_,opts,ok⟩ := bind_read ok
      unfold configure at opts
      obtain ⟨_,_,opts⟩ := bind_read opts
      cases opts
      obtain ⟨_,seen,ok⟩ := bind_read ok
      cases ok
      exact ⟨rfl,parsed,seen⟩
  · contradiction

/-- Successful termination witnesses a fixed point, not just exhaustion
of the iteration bound. Reinstalling the definitions at that point leaves
the physical files, including their ordering and declarations, unchanged. -/
theorem settled {ctx : Context} {fuel : Nat} {initial : List String} {opt : LinkOptions}
    (ok : settle ctx fuel initial = .ok opt) :
    ∃ active cs ds before final,
      opt.script = (render ctx.base ctx.fragments active).script ∧
      opt.script.bind Script.script = some cs ∧ ScriptSymbols.declarations opt = .ok ds ∧
      ctx.inspect (ScriptSymbols.supply opt ctx.permanent) = .ok before ∧
      ctx.inspect (ScriptSymbols.supply opt (ds.map ScriptSymbols.placeholder)) = .ok final ∧
      before.selection = final.selection ∧
      ∀ n, n ∈ active ↔ n ∈ offers ctx.fragments ∧
        lookup before.input (symbolKey n) = none ∧ Demand before.input cs n := by
  induction fuel generalizing initial with
  | zero => contradiction
  | succ k ih =>
    rw [settle] at ok
    obtain ⟨t,trial,ok⟩ := bind_read ok
    dsimp only at ok
    split at ok
    · apply ih ok
    · rename_i same
      simp at same
      obtain ⟨final,installed,ok⟩ := bind_read ok
      obtain ⟨_,stable,ok⟩ := bind_read ok
      cases ok
      obtain ⟨rendered,parsed,seen⟩ := surveyed trial
      unfold Context.install at installed
      obtain ⟨ds,decl,installed⟩ := bind_read installed
      refine ⟨initial,t.commands,ds,t.snapshot,final,rendered,parsed,decl,seen,installed,
        of_decide_eq_true (checked stable),?_⟩
      rw [same]
      exact active_iff _ _ _

end LinkReference.ScriptProvide
