import LinkDemandHistory

/-! Constructive cases of the planner. No completed run, final object
set or observed image is needed to prove the one-round result. -/
namespace LinkDemand
open LinkAdoption LinkReaders

/-- The resize check precedes the ordinary address checks. Other causes
of retry, including promotions, may produce further rounds. -/
def ask (p : Attempt) (seen : List Nat) :=
  let sizes := pendingSizes p seen
  if p.flag && !sizes.isEmpty then some sizes
  else LinkPrefilter.Mir.request (retired p.defs) seen

theorem ask_none (p : Attempt) (seen : List Nat) :
    ask p seen = none ↔ settled p seen := by
  unfold ask settled
  cases p.flag <;> cases pendingSizes p seen <;> simp

def finish (d : Index) (c : Env) (o : Objects) (rs : List Round) (p : Attempt) :
    Option State := do
  let t ← run (service c d o) (initial o) rs
  if (ask p t.names).isSome then none else some t

variable {d : Index} {c : Env} {o : Objects} {rs : List Round} {p : Attempt} {t : State}

theorem accepts (coherent : Coherent d) :
    finish d c o rs p = some t ↔ Accepted d c o rs p t := by
  constructor
  · unfold finish
    cases ran : run (service c d o) (initial o) rs with
    | none => simp
    | some u =>
      cases request : ask p u.names with
      | none =>
        simp [request]
        intro eq
        subst t
        exact ⟨coherent,ran,(ask_none _ _).mp request⟩
      | some ks => simp [request]
  · intro h
    simp [finish,h.ran,(ask_none _ _).mpr h.done]

/-- Pending names shrink by exactly the names adopted. This remains
true for duplicate definitions and ambiguous old image lookups. -/
theorem pending_iff (p : Attempt) (seen : List Nat) (k : Nat) :
    k ∈ pendingSizes p seen ↔ k ∈ pendingSizes p [] ∧ k ∉ seen := by
  simp only [pendingSizes,Mir.pending,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨r,⟨⟨row,new⟩,diff⟩,rfl⟩
    exact ⟨⟨r,⟨⟨row,by simp⟩,diff⟩,rfl⟩,by simpa using new⟩
  · rintro ⟨⟨r,⟨⟨row,_⟩,diff⟩,rfl⟩,new⟩
    exact ⟨r,⟨⟨row,by simpa using new⟩,diff⟩,rfl⟩

def resizeRound (p : Attempt) : Round :=
  ⟨.addresses (pendingSizes p []),fun _ => false,fun _ => false⟩

/-- Arbitrarily many size changes with stable addresses, readable objects,
no required-name veto and enough room. Replanning here leaves the same
publication records. All and only affected users join the previous whole set. -/
theorem one_round (coherent : Coherent d) (c : Env) (o : Objects) (p : Attempt)
    (flag : p.flag = true) (changed : pendingSizes p [] ≠ [])
    (pins : retired p.defs = [])
    (permitted : ∀ k ∈ pendingSizes p [], k ∉ c.required)
    (readable : d.unreadable (pendingSizes p []) = false)
    (fits : budget (service c d o) o (remaining d o (pendingSizes p [])) = .iterate) :
    ask p [] = some (pendingSizes p []) ∧
    ∃ t, finish d c o [resizeRound p] p = some t ∧ t.promotions = [] ∧
      ∀ i, i ∈ t.whole ↔ i ∈ LinkClosure.expected d.objects (pendingSizes p []) ∨ i ∈ o.whole := by
  constructor
  · simp [ask,flag,changed]
  let r := resizeRound p
  have lookup : (service c d o).users ((initial o).names ++ r.move.keys) =
      some (remaining d o (pendingSizes p [])) := by simp [initial,r,resizeRound,Move.keys,service,users,readable]
  have ready : (advance (service c d o) (initial o) r).isSome := by
    apply (succeeds (distinct c d o)).mpr
    refine ⟨⟨by simp [initial],permitted,True.intro⟩,_,lookup,
      (budget_exact _ _ _).mp fits |>.1,(budget_exact _ _ _).mp fits |>.2,?_⟩
    intro k _
    simp [LinkAdoption.readable,r,resizeRound]
  obtain ⟨u,step⟩ := Option.isSome_iff_exists.mp ready
  obtain ⟨_,_,_,_,_,_,keys,ps⟩ := advance_exact.mp step
  have names : u.names = pendingSizes p [] := keys
  have empty : pendingSizes p u.names = [] := by
    cases h : pendingSizes p u.names with
    | nil => rfl
    | cons k ks =>
      have hit := (pending_iff p u.names k).mp (by simp [h])
      exact False.elim (hit.2 (names.symm ▸ hit.1))
  have done : settled p u.names := by simp [settled,pins,LinkPrefilter.Mir.request,
    LinkPrefilter.Mir.pending,empty]
  refine ⟨u,(accepts coherent).mpr ⟨coherent,?_,done⟩,ps,?_⟩
  · change run _ _ [r] = _
    rw [run, step]
    rfl
  · obtain ⟨_,us,found,_,whole⟩ := reached step (distinct c d o)
    rw [keys,lookup] at found
    cases found
    intro i
    rw [whole,remaining_iff coherent]
    change (_ ∧ _ ∉ o.whole ∨ _ ∈ o.whole) ↔ _
    by_cases m : i ∈ o.whole <;> simp [m]

end LinkDemand
