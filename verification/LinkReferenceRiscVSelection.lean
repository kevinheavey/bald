import LinkReferenceRiscVLoadBound

/-! Composition of direct-load selection with exact instruction selection.
Each subset gets its own GOT, relocation rows and alignment problem. -/
namespace LinkReference.RiscV.GotRelax
open Arch LinkObjects LinkPlan Relr.Elf RelaxSearch

def Subset (base : Backend) (j : Job) (rs chosen : List Fixup) :=
  Plan alternatives (sites base j rs) [] chosen

/-- Every predicate on the eligible sites gives a branch of the search. -/
theorem subset (base j rs) (use : Fixup → Bool) :
    Subset base j rs (((sites base j rs).filter use).reverse) := by
  have all (rows acc : List Fixup) :
      Plan alternatives rows acc ((rows.filter use).reverse ++ acc) := by
    induction rows generalizing acc with
    | nil => exact .leaf
    | cons r rows ih =>
      by_cases h : use r
      · simp only [List.filter_cons,h,ite_true,List.reverse_cons,List.append_assoc,
          List.singleton_append]
        exact .step (o := some r) (by simp [alternatives]) (ih _)
      · simp only [List.filter_cons,h]
        exact .step (o := none) (by simp [alternatives]) (ih _)
  simpa [Subset] using all (sites base j rs) []

theorem exact_loads {base} (law : Preserves base) (j rs) :
    (loads base j rs).Best
      (fun result => Subset base j rs result.1 ∧ attempt base j rs result.1 = .ok result.2)
      ((loads base j rs).maximize (sites base j rs)) := by
  have bound := loads_bounded law j rs
  have spec := Problem.optimal _ bound (sites base j rs)
  have yes (x : List Fixup × Job) :
      (loads base j rs).Feasible (sites base j rs) [] x ↔
      Subset base j rs x.1 ∧ attempt base j rs x.1 = .ok x.2 := by
    constructor
    · rintro ⟨chosen,plan,ok⟩
      cases step : attempt base j rs chosen with
      | error => simp [loads,step,Except.toOption] at ok
      | ok out =>
        simp only [loads,step,Except.toOption,Option.map_some,Option.some.injEq] at ok
        cases ok
        exact ⟨plan,step⟩
    rintro ⟨plan,done⟩
    exact ⟨x.1,plan,by simp [loads,done,Except.toOption]⟩
  rw [show _ = _ from funext (fun x => propext (yes x))] at spec
  exact spec

theorem selects {base j rs out} (law : Preserves base) (ok : (wrap base).relocate j rs = .ok out) :
    ∃ chosen, Subset base j rs chosen ∧ attempt base j rs chosen = .ok out ∧
      ∀ other alt, Subset base j rs other → attempt base j rs other = .ok alt →
        footprint out ≤ footprint alt ∧ (footprint out = footprint alt → other.length ≤ chosen.length) := by
  obtain ⟨sound,top⟩ := exact_loads law j rs
  simp only [wrap,best] at ok
  split at ok <;> try contradiction
  rename_i chosen result found
  cases ok
  obtain ⟨valid,linked⟩ := sound _ found
  refine ⟨chosen,valid,linked,?_⟩
  intro other alt plan success
  obtain ⟨x,eq,le⟩ := top (other,alt) ⟨plan,success⟩
  rw [found] at eq
  cases eq
  simp [loads,RelaxSearch.covers] at le
  omega

theorem success {base j rs chosen out} (law : Preserves base) (valid : Subset base j rs chosen)
    (linked : attempt base j rs chosen = .ok out) :
    ∃ final, (wrap base).relocate j rs = .ok final := by
  obtain ⟨⟨picked,final⟩,eq,_⟩ := (exact_loads law j rs).2 (chosen,out) ⟨valid,linked⟩
  exact ⟨final,by simp [wrap,best,eq]⟩

/-- Any feasible set of loads and instruction widths implies success of
the wrapped backend. Its output is no larger than that particular layout. -/
theorem global_minimum {flags relax gp j rs chosen k fields choices s}
    (loadsOK : Subset (backend flags relax gp) j rs chosen)
    (selected : select j rs chosen = .ok (k,fields))
    (widthsOK : Allowed (if relax then fields.filterMap (candidate k fields gp) else []) choices)
    (feasible : solve (if flags % 2 == 1 then 2 else 4) k fields choices = .ok s) :
    ∃ final, (wrap (backend flags relax gp)).relocate j rs = .ok final ∧
      footprint final ≤ footprint s.output := by
  obtain ⟨out,linked⟩ := complete widthsOK feasible
  have step : attempt (backend flags relax gp) j rs chosen = .ok out := by
    simp [attempt,selected,Bind.bind,Except.bind]
    exact linked
  obtain ⟨final,ok⟩ := success (preserves _ _ _) loadsOK step
  obtain ⟨_,_,_,best⟩ := selects (preserves _ _ _) ok
  obtain ⟨_,_,_,_,_,shortest⟩ := globally_optimal linked (initial_savings k fields relax gp)
  exact ⟨final,ok,Nat.le_trans (best _ _ loadsOK step).1 (shortest _ _ widthsOK feasible).1⟩

end LinkReference.RiscV.GotRelax
