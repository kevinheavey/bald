import LinkReferenceRiscVSavingProofs

/-! A mixture of direct and indirect loads cannot remove more bytes
than their row-wise maximum savings plus the removable GOT slots. -/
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

private theorem fewer {α} {p q : α → Bool} (incl : ∀ a, p a → q a) (xs : List α) :
    (xs.filter p).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    by_cases h : p a
    · simp [h,incl a h,ih]
    simp only [List.filter_cons,h,Bool.false_eq_true,ite_false]
    split <;> simp [ih] <;> omega

/-- Committing to fewer bypasses can only increase the number of
slots that must be kept. Shared keys are counted once per slot. -/
theorem retained_mono {chosen possible : List Fixup} (sub : chosen ⊆ possible) (j rs) :
    retainedBytes j rs (chosenAt possible) ≤ retainedBytes j rs (chosenAt chosen) := by
  have hi (r : Fixup) (h : chosenAt chosen r) : chosenAt possible r := by
    obtain ⟨x,m,ok⟩ := List.any_eq_true.mp h
    exact List.any_eq_true.mpr ⟨x,sub m,ok⟩
  unfold retainedBytes
  apply Nat.mul_le_mul_left
  apply fewer
  intro site present
  cases hk : site.key with
  | none => simp [hk] at present
  | some k =>
    simp only [hk,Option.any_some,List.contains_iff_mem,List.mem_filterMap] at present ⊢
    obtain ⟨r,mem,key⟩ := present
    refine ⟨r,?_,key⟩
    simp only [List.mem_filter,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at mem ⊢
    exact ⟨mem.1,mem.2.imp_right fun ok => ⟨ok.1,by
      cases h : chosenAt chosen r
      · rfl
      have := hi r h
      simp [this] at ok⟩⟩

theorem minimum_size {base j rs chosen possible out} (law : Preserves base) (sub : chosen ⊆ possible)
    (ok : attempt base j rs chosen = .ok out) :
    beforeEdits j rs possible - (rs.map (allowance j rs)).sum ≤ footprint out := by
  obtain ⟨⟨k,result⟩,plan,linked⟩ := bind_read ok
  have bound := (law _ _ _ linked).2
  unfold beforeEdits
  have same := original j rs
  have kept := retained_mono sub j rs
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
  have limits := rows_bounded j rs (chosenAt chosen)
  have size := checked bytes
  simp only [decide_eq_true_eq] at size
  omega

private theorem available {choices acc result} (plan : Plan alternatives choices acc result) :
    result ⊆ choices ++ acc := by
  induction plan with
  | leaf => simp
  | @step o r rows acc result mem _ ih =>
    intro x hx
    have h := ih hx
    cases o with
    | none => exact List.mem_cons_of_mem _ h
    | some a =>
      simp [alternatives] at mem
      subst a
      simp only [add,List.mem_append,List.mem_cons] at h ⊢
      rcases h with m | eq | m
      · exact .inl (.inr m)
      · exact .inl (.inl eq)
      exact .inr m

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
    have le := minimum_size law (available plan) ok
    have n := count plan
    simp [loads,RelaxSearch.covers]
    omega

end LinkReference.RiscV.GotRelax
