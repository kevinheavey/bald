import LinkReferenceRiscVSavingProofs

/-! A mixture of direct and indirect loads cannot remove more bytes
than their row-wise maximum savings plus the entire GOT. -/
namespace LinkReference.RiscV.GotRelax
open Arch LinkObjects LinkPlan Relr.Elf RelaxSearch

private theorem alternative (j rs use r) :
    convert j rs use false r = r ∨
    convert j rs use false r = convert j rs (fun _ => true) false r := by
  unfold convert
  split <;> try simp
  split <;> try simp
  split <;> simp_all

private theorem map_limit {xs : List Fixup} (f g : Fixup → Nat)
    (le : ∀ r, f r ≤ g r) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons r xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (le r) ih

private theorem original (j : Job) (rs : List Fixup) : (rs.map capacity).sum ≤ (rs.map (allowance j rs)).sum :=
  map_limit _ _ fun _ => Nat.le_max_left _ _

theorem rows_bounded (j rs use) :
    ((rows j rs use).map capacity).sum ≤ (rs.map (allowance j rs)).sum := by
  unfold rows
  split
  · rw [List.map_map]
    apply map_limit
    intro r
    simp only [Function.comp_apply,allowance]
    rcases alternative j rs use r with h|h
    · rw [h]; exact Nat.le_max_left _ _
    rw [h]; exact Nat.le_max_right _ _
  exact original j rs

private theorem included (j : Job) : outsideTable j ≤ footprint j := by
  unfold outsideTable footprint
  generalize j.parts = ps
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    simp only [List.filter_cons,List.map_cons,List.sum_cons]
    split <;> (try simp only [List.map_cons,List.sum_cons]) <;> omega

theorem minimum_size {base j rs chosen out} (law : Preserves base)
    (ok : attempt base j rs chosen = .ok out) : minimumSize j rs ≤ footprint out := by
  obtain ⟨⟨k,result⟩,plan,linked⟩ := bind_read ok
  have bound := (law _ _ _ linked).2
  unfold minimumSize
  have same := original j rs
  have input := included j
  unfold select at plan
  split at plan
  · cases plan; omega
  unfold direct at plan
  split at plan
  · cases plan; omega
  obtain ⟨_,_,step⟩ := bind_read plan
  obtain ⟨_,_,step⟩ := bind_read step
  obtain ⟨_,bytes,done⟩ := bind_read step
  cases done
  have limits := rows_bounded j rs
    (fun hi => chosen.any fun r => r.owner == hi.owner && r.offset == hi.offset)
  have size := checked bytes
  simp only [decide_eq_true_eq] at size
  omega

private theorem count {choices acc result} (plan : Plan alternatives choices acc result) :
    result.length ≤ choices.length + acc.length := by
  induction plan with
  | leaf => simp
  | @step o r rows acc result _ _ ih =>
    cases o <;> simp only [add,List.length_cons] at * <;> omega

theorem loads_bounded {base} (law : Preserves base) (j rs) : (loads base j rs).Bounded := by
  intro remaining acc limit bound chosen plan result success
  simp only [loads] at bound
  cases bound
  cases ok : attempt base j rs chosen with
  | error => simp [loads,ok,Except.toOption] at success
  | ok out =>
    simp only [loads,ok,Except.toOption,Option.map_some,Option.some.injEq] at success
    cases success
    have le := minimum_size law ok
    have n := count plan
    simp [loads,RelaxSearch.covers]
    omega

end LinkReference.RiscV.GotRelax
