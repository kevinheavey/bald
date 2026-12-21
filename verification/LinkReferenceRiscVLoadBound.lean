import LinkReferenceRiscVProgress

/-! If both forms of every load have fixed width, every mixed plan also
has fixed width. In that case the input bytes outside the GOT give a
lower bound on the size of every result, independent of table placement. -/
namespace LinkReference.RiscV.GotRelax
open Arch LinkObjects LinkPlan Relr.Elf RelaxSearch

def Preserves (base : Backend) :=
  ∀ j rs out, rs.all fixedWidth → base.relocate j rs = .ok out → footprint out = footprint j

theorem preserves (flags relax gp) : Preserves (backend flags relax gp) := by
  intro j rs out fixed linked
  have all := List.all_eq_true.mp fixed
  have no : rs.filterMap (candidate j rs gp) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e mem
    obtain ⟨r,h,ok⟩ := List.mem_filterMap.mp mem
    simp [candidate,all r h] at ok
  have zero : rs.filter (·.code == 43) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r mem
    obtain ⟨h,isAlign⟩ := List.mem_filter.mp mem
    simpa [fixedWidth,beq_iff_eq.mp isAlign] using all r h
  change settle (if flags % 2 == 1 then 2 else 4) j rs
    (if relax then rs.filterMap (candidate j rs gp) else []) = .ok out at linked
  simp only [no,ite_self] at linked
  obtain ⟨s,selected,done⟩ := bind_read linked
  cases done
  obtain ⟨es,plan,ok⟩ := (exact_search _ _ _ _).1 s (by rw [selected]; rfl)
  obtain ⟨_,size,bytes,_⟩ := solve_result ok
  simp only [Allowed,ordered,List.mergeSort_nil] at plan
  cases plan
  simpa [size,padRows,zero,forecast,saving] using bytes

private theorem alternative (j rs use r) :
    convert j rs use false r = r ∨
    convert j rs use false r = convert j rs (fun _ => true) false r := by
  unfold convert
  split <;> try simp
  split <;> try simp
  split <;> simp_all

private theorem fixed_rows {j rs} (original : rs.all fixedWidth)
    (directs : (rows j rs (fun _ => true)).all fixedWidth) (use : Fixup → Bool) :
    (rows j rs use).all fixedWidth := by
  unfold rows at directs ⊢
  split <;> rename_i h
  · rw [ite_eq_left h] at directs
    apply List.all_eq_true.mpr
    intro r mem
    obtain ⟨s,member,rfl⟩ := List.mem_map.mp mem
    rcases alternative j rs use s with eq|eq
    · rw [eq]
      exact List.all_eq_true.mp original _ member
    rw [eq]
    exact List.all_eq_true.mp directs _ (List.mem_map_of_mem member)
  exact original

private theorem included (j : Job) : outsideTable j ≤ footprint j := by
  unfold outsideTable footprint
  generalize j.parts = ps
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    simp only [List.filter_cons,List.map_cons,List.sum_cons]
    split <;> (try simp only [List.map_cons,List.sum_cons]) <;> omega

private theorem fixed_loads {base j rs chosen out} (law : Preserves base)
    (original : rs.all fixedWidth) (directs : (rows j rs (fun _ => true)).all fixedWidth)
    (ok : attempt base j rs chosen = .ok out) : outsideTable j ≤ footprint out := by
  obtain ⟨⟨k,result⟩,plan,linked⟩ := bind_read ok
  unfold select at plan
  split at plan
  · cases plan
    rw [law _ _ _ original linked]
    exact included j
  unfold direct at plan
  split at plan
  · cases plan
    rw [law _ _ _ original linked]
    exact included j
  obtain ⟨_,_,step⟩ := bind_read plan
  obtain ⟨_,_,step⟩ := bind_read step
  obtain ⟨_,bytes,done⟩ := bind_read step
  cases done
  rw [law _ _ _ (fixed_rows original directs _) linked]
  simp only [need,decide_eq_true_eq] at bytes
  split at bytes <;> first | assumption | contradiction

private theorem count {choices acc result} (plan : Plan alternatives choices acc result) :
    result.length ≤ choices.length + acc.length := by
  induction plan with
  | leaf => simp
  | @step o r rows acc result _ _ ih =>
    cases o <;> simp only [add,List.length_cons] at * <;> omega

theorem loads_bounded {base} (law : Preserves base) (j rs) : (loads base j rs).Bounded := by
  intro remaining acc limit bound chosen plan result success
  simp only [loads] at bound
  split at bound <;> try contradiction
  rename_i both
  obtain ⟨original,directs⟩ := Bool.and_eq_true_iff.mp both
  cases bound
  cases ok : attempt base j rs chosen with
  | error => simp [loads,ok,Except.toOption] at success
  | ok out =>
    simp only [loads,ok,Except.toOption,Option.map_some,Option.some.injEq] at success
    cases success
    have le := fixed_loads law original directs ok
    have n := count plan
    simp [loads,RelaxSearch.covers]
    omega

end LinkReference.RiscV.GotRelax
