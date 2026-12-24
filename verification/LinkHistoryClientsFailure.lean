import LinkHistoryClientsProofs

/-! If a candidate works by itself and fails in the full project, find
a specific *incumbent* affected by the proposed change. The old files
and a working recipe for that same consumer are still available. -/
namespace LinkHistoryClients
open LinkDelta.Planned
variable {α : Type} {p : Policy α} {s t : Directory α} {e : Change α} {why : String}

private theorem failed {rs : List (Recipe α)} {fs}
    (bad : checkAll p fs rs = .error why) : ∃ r ∈ rs, r.check p fs = .error why := by
  induction rs with
  | nil => contradiction
  | cons r rs ih =>
    rw [checkAll] at bad
    cases h : r.check p fs with
    | ok => rw [h] at bad
            obtain ⟨u,mem,eq⟩ := ih bad
            exact ⟨u,List.mem_cons_of_mem _ mem,eq⟩
    | error msg =>
      rw [h] at bad
      cases bad
      exact ⟨r,List.mem_cons_self,h⟩

theorem downstream (ok : Consistent p s) (single : candidate p true (alone s) e = .ok t)
    (bad : candidate p true s e = .error why) :
    advance p true s e = s ∧
    ∃ r ∈ s.live, r.dst ≠ e.recipe.dst ∧ e.recipe.dst ∈ r.keys ∧
      r.check p t.files = .error why ∧ r.check p s.files = .ok () := by
  refine ⟨rejected bad,?_⟩
  simp only [candidate,alone,↓reduceIte] at single
  obtain ⟨b,native,rest⟩ := LinkObjects.bind_read single
  obtain ⟨a,lean,rest⟩ := LinkObjects.bind_read rest
  obtain ⟨_,tests,rest⟩ := LinkObjects.bind_read rest
  cases rest
  rw [checkAll] at tests
  obtain ⟨_,self,_⟩ := LinkObjects.bind_read tests
  simp only [candidate,↓reduceIte,native] at bad
  change ((incremental s.files.reference (e.recipe.edit p)) >>= _) = _ at bad
  rw [lean] at bad
  let deps := (retained s e.recipe.dst).filter (fun r => e.recipe.dst ∈ r.keys)
  let files := (put s e.recipe a b).files
  have own : e.recipe.check p files = .ok () := self
  change (checkAll p files (e.recipe :: deps) >>= _) = _ at bad
  rw [checkAll,own] at bad
  cases h : checkAll p files deps with
  | ok => simp [h,Bind.bind,Except.bind] at bad; contradiction
  | error msg =>
    simp [h,Bind.bind,Except.bind] at bad
    subst msg
    obtain ⟨r,mem,reason⟩ := failed h
    obtain ⟨prior,key⟩ := List.mem_filter.mp mem
    obtain ⟨member,other⟩ := List.mem_filter.mp prior
    exact ⟨r,member,by simpa using other,of_decide_eq_true key,reason,ok _ member⟩

end LinkHistoryClients
