import ProviderChoice

/-! What the theorems about providers say of two archive members. In one archive both define name 1, and the second also name 0. In the other each defines one name. -/
open Aeneas Aeneas.Std Result bald_archive_providers
open ProviderLists
namespace ProviderListsExample

private def slice (l : List Std.Usize) (h : l.length ≤ 100) : Slice Std.Usize := .from l (by scalar_tac)
def shared : Slice (Slice Std.Usize) := .from [slice [1#usize] (by decide),slice [1#usize,0#usize] (by decide)] (by simp; scalar_tac)
def apart : Slice (Slice Std.Usize) := .from [slice [1#usize] (by decide),slice [0#usize] (by decide)] (by simp; scalar_tac)
def view : core.convert.AsRef (Slice Std.Usize) (Slice Std.Usize) := ⟨fun s => ok s⟩
def blank (x : Std.Usize) : alloc.vec.Vec Std.Usize := alloc.vec.Vec.from [x,x] (by simp; scalar_tac)

private theorem shared_claims : from_ id shared 0 = [(1,0),(1,1),(0,1)] := by
  simp [from_,shared,slice,claims,ones]
private theorem apart_claims : from_ id apart 0 = [(1,0),(0,1)] := by
  simp [from_,apart,slice,claims,ones]
private theorem claims_ : claims 0 [[1#usize],[1#usize,0#usize]] = [(1,0),(1,1),(0,1)] := by simp [claims,ones]

/-- Two members define name 1, so `group` makes a list for each name. -/
theorem grouped : ∃ p, group view (blank 0#usize) shared = ok (some p) ∧ Groups p [(1,0),(1,1),(0,1)] 2 := by
  obtain ⟨p,run,iff,all⟩ := group_exact view id (fun _ => rfl) shared (blank 0#usize) 2 (by simp [Reads,blank,table]; decide) (by rw [shared_claims]; simp; scalar_tac)
  rw [shared_claims] at iff all
  have some_ := iff.mpr (by decide)
  obtain ⟨q,rfl⟩ := Option.isSome_iff_exists.mp some_
  exact ⟨q,run,all q rfl⟩

/-- In the other archive each name has one provider. -/
theorem unique : ∃ d, enter_unique view (blank core.num.Usize.MAX).slice apart = ok (Claimed.Once,d) ∧ Groups (.Single ⟨d⟩) [(1,0),(0,1)] 2 := by
  obtain ⟨v,d,run,iff,all⟩ := unique_exact view id (fun _ => rfl) apart (blank core.num.Usize.MAX).slice 2 (by
    simp [Reads,blank,table]; rfl)
  rw [apart_claims] at iff all
  obtain rfl := iff.mpr ⟨by decide,fun i => by
    by_cases a : i = 1
    · subst a; decide
    · by_cases b : i = 0
      · subst b; decide
      · simp [row,Ne.symm a,Ne.symm b]⟩
  exact ⟨d,run,all rfl⟩

/-- Name 1 comes from the first member, or from the second if the first is selected already. -/
theorem chosen : ∃ o : IdMemberOrder, o.selected.val = [true,false] ∧
    (∃ r, IdMemberOrder.first_provider o 1#usize = ok r ∧ r.map (·.val) = some 0) ∧
    ∃ r, IdMemberOrder.first_unselected_provider o 1#usize = ok r ∧ r.map (·.val) = some 1 := by
  obtain ⟨p,_,groups⟩ := grouped
  rw [← claims_] at groups
  let o : IdMemberOrder := ⟨p,alloc.vec.Vec.from [true,false] (by simp; scalar_tac)⟩
  have two : o.selected.val = [true,false] := alloc.vec.Vec.from_val ..
  obtain ⟨r,run,is⟩ := ProviderLists.first_exact o _ 2 1#usize groups (by simp; scalar_tac) (by rw [claims_]; simp; scalar_tac)
  obtain ⟨s,run',is'⟩ := ProviderLists.choose_exact o _ 2 1#usize groups (by rw [two]; rfl) (by rw [claims_]; simp; scalar_tac)
  refine ⟨o,two,⟨r,run,is.trans (by decide +kernel)⟩,s,run',is'.trans ?_⟩
  unfold ProviderLists.firstOpen ProviderLists.open_
  rw [two]
  decide +kernel

#print axioms grouped
#print axioms unique
#print axioms chosen
end ProviderListsExample
