import LinkReferenceRiscVLayout
import LinkReferenceRiscVProgress

/-! For a given section order and extension plan, a successful assignment
of bypasses and instruction widths bounds the file cost returned by
the two nested searches. -/
namespace LinkReference.RiscV.LayoutSearch
open Arch LinkObjects LinkPlan Relr.Elf RelaxSearch

private theorem window_check (base : Backend) (j : Job) (rs : List Fixup) :
    (widths base j rs).Necessary := by
  rintro remaining acc out ⟨es,plan,linked⟩
  change (solve base.ialign j rs es).toOption.map Solution.output = some out at linked
  simp only [widths,decide_eq_true_eq]
  split
  · rename_i order
    cases step : solve base.ialign j rs es with
    | error msg => simp [step,Except.toOption] at linked
    | ok s =>
      obtain ⟨_,edits,_,_,fits⟩ := solve_result step
      rw [edits] at fits
      exact Window.possible_of_fits order plan fits
  rfl

theorem minimum {base j rs chosen k fields es s}
    (bypasses : Plan GotRelax.alternatives (GotRelax.sites base j rs) [] chosen)
    (selected : GotRelax.select j rs chosen = .ok (k,fields))
    (choices : Plan Edit.alternatives
      (ordered (if base.mayRelax then fields.filterMap (candidate k fields base.mayUseGP) else [])) [] es)
    (encoded : solve base.ialign k fields es = .ok s) :
    ∃ out, (backend base).relocate j rs = .ok out ∧
      covers (score out) (score s.output) ∧ fileEnd out ≤ fileEnd s.output := by
  have widthBound : (widths base k fields).Bounded := by
    intro _ _ _ h
    contradiction
  have loadBound : (loads base j rs).Bounded := by
    intro _ _ _ h
    contradiction
  obtain ⟨mid,found,small⟩ := (Problem.optimal _ widthBound _ (window_check _ _ _)).2 s.output
    ⟨es,choices,by simp [widths,encoded,Except.toOption]⟩
  have success : (loads base j rs).run chosen = some mid := by
    simp only [loads,selected,Except.toOption,Option.bind_eq_bind,Option.bind]
    exact found
  obtain ⟨out,won,better⟩ := (Problem.optimal _ loadBound _).2 mid ⟨chosen,bypasses,success⟩
  have bound : covers (score out) (score s.output) := covers_trans better small
  refine ⟨out,by simp [backend,won,pure,Except.pure],bound,?_⟩
  simp [RelaxSearch.covers,score] at bound
  omega

end LinkReference.RiscV.LayoutSearch
