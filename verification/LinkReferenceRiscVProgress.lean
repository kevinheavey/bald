import LinkReferenceRiscV
import LinkReferenceTables

/-! The decreasing measure counts only optional shortening. Every change
to an outstanding choice strictly decreases that measure. On success,
the final pass is a fixed point for the actual reflowed addresses. -/
namespace LinkReference.RiscV
open Arch LinkObjects LinkPlan Relr.Elf

def Saves (choices : List Edit) := ∀ e ∈ choices, 0 < e.saving

theorem initial_savings (j : Job) (rs : List Fixup) (relax gp : Bool) :
    Saves (if relax then rs.filterMap (candidate j rs gp) else []) := by
  intro e mem
  split at mem
  · obtain ⟨_,_,picked⟩ := List.mem_filterMap.mp mem
    exact of_decide_eq_true (Option.filter_eq_some_iff.mp picked).2
  cases mem

private theorem wider {e f : Edit} {n : Nat}
    (ok : e.widenTo n = some f) :
    f = e ∨ (0 < f.saving ∧ f.saving < e.saving) := by
  unfold Edit.widenTo at ok
  split at ok
  · cases ok
    exact Or.inl rfl
  split at ok
  · rename_i room
    cases ok
    simp only [Bool.and_eq_true,decide_eq_true_eq] at room
    right
    simp only [Edit.saving]
    omega
  cases ok

theorem widening {j placed edits e f} (ok : widen j placed edits e = some f) :
    f = e ∨ (0 < f.saving ∧ f.saving < e.saving) := by
  unfold widen at ok
  dsimp only at ok
  split at ok
  · simp [guard] at ok
    split at ok <;> try contradiction
    cases ok
    exact Or.inl rfl
  split at ok
  · split at ok
    · cases ok
      exact Or.inl rfl
    simp [guard] at ok
    split at ok <;> try contradiction
    exact wider ok
  split at ok
  · cases ok
    exact Or.inl rfl
  simp [guard] at ok
  split at ok <;> try contradiction
  exact wider ok

private theorem saving_cons (e : Edit) (xs : List Edit) :
    saving (e::xs) = e.saving + saving xs := by simp [saving]

theorem progress (j placed : Job) (edits : List Edit) {choices : List Edit}
    (pos : Saves choices) :
    let next := choices.filterMap (widen j placed edits)
    Saves next ∧ (next = choices ∨ saving next < saving choices) := by
  induction choices with
  | nil => exact ⟨pos,.inl rfl⟩
  | cons e es ih =>
    have kept := pos e (by simp)
    obtain ⟨tail,more⟩ := ih (fun x h => pos x (List.mem_cons_of_mem _ h))
    have le : saving (es.filterMap (widen j placed edits)) ≤ saving es := by
      rcases more with same|lt
      · rw [same]; exact Nat.le_refl _
      · exact Nat.le_of_lt lt
    dsimp only
    cases h : widen j placed edits e with
    | none =>
      rw [List.filterMap_cons_none h,saving_cons]
      exact ⟨tail,.inr (by omega)⟩
    | some f =>
      rw [List.filterMap_cons_some h,saving_cons,saving_cons]
      rcases widening h with rfl|⟨pos,lt⟩
      · refine ⟨?_,?_⟩
        · intro x mem
          rcases List.mem_cons.mp mem with rfl|inTail
          · exact kept
          · exact tail x inTail
        · rcases more with same|lt
          · exact Or.inl (by rw [same])
          · exact Or.inr (by omega)
      refine ⟨?_,.inr (by omega)⟩
      intro x mem
      rcases List.mem_cons.mp mem with rfl|inTail
      · exact pos
      · exact tail x inTail

theorem recovery {choices : List Edit} (pos : Saves choices) (site : Fixup) :
    Saves (recoverPadding site choices) := by
  intro f mem
  obtain ⟨e,orig,kept⟩ := List.mem_filterMap.mp mem
  split at kept
  · cases kept
    exact pos _ orig
  split at kept
  · rcases wider kept with rfl|lt
    · exact pos _ orig
    · exact lt.1
  cases kept

def Stable (align : Nat) (j : Job) (rs : List Fixup) (s : Solution) : Prop :=
  Saves s.choices ∧ ∃ placed,
    padding j rs s.choices = .ok s.edits ∧ resize s.edits j = .ok placed ∧
    s.choices.filterMap (widen j placed s.edits) = s.choices ∧
    let moved := rs.map (moveFixup j s.edits)
    materialize placed moved (fun r => encode align placed moved r) = .ok s.output

private theorem stable {align j rs choices out}
    (ok : solve align j rs choices = .ok out) (pos : Saves choices) : Stable align j rs out := by
  generalize h : saving choices = n
  induction n using Nat.strongRecOn generalizing choices with
  | ind n ih =>
    rw [solve] at ok
    obtain ⟨plan,scan,next⟩ := bind_read ok
    cases plan with
    | blocked site reason =>
      dsimp only at next
      split at next
      · rename_i less
        exact ih _ (h ▸ less) next (recovery pos site) rfl
      cases next
    | ready edits =>
      have aligns : padding j rs choices = .ok edits := by
        simp [padding,scan,Bind.bind,Except.bind,pure,Except.pure]
      obtain ⟨placed,layout,done⟩ := bind_read next
      obtain ⟨nextPos,changed⟩ := progress j placed edits pos
      dsimp only at done
      split at done
      · rename_i less
        exact ih _ (h ▸ less) done nextPos rfl
      rename_i final
      obtain ⟨_,encoded,more⟩ := bind_read done
      obtain ⟨_,_,more⟩ := bind_read more
      obtain ⟨_,_,last⟩ := bind_read more
      cases last
      exact ⟨pos,_,aligns,layout,changed.resolve_right final,encoded⟩

private theorem substitute_pos {choices e} (pos : Saves choices) (yes : 0 < e.saving) :
    Saves (substitute choices e) := by
  intro f mem
  rcases List.mem_cons.mp mem with rfl|mem
  · exact yes
  exact pos f (List.mem_filter.mp mem).1

/-- A sweep never sacrifices padding-adjusted savings. The result is
stable under widening and no eligible single-site trial succeeds. -/
theorem optimized {align j rs current} (ok : Stable align j rs current)
    (available : List Edit) :
    let best := optimize (solve align j rs) available current
    Stable align j rs best ∧ saving current.choices ≤ saving best.choices ∧
    saving current.edits ≤ saving best.edits ∧ improvement (solve align j rs) available best = none := by
  induction current using optimize.induct (solve align j rs) available with
  | case1 s done =>
    rw [optimize]
    dsimp only
    split
    · exact ⟨ok,Nat.le_refl _,Nat.le_refl _,done⟩
    · rename_i again
      rw [done] at again
      cases again
  | case2 s next step ih =>
    obtain ⟨more,_,keeps,e,_,positive,found⟩ := improves step
    obtain ⟨final,choices,edits,no⟩ := ih (stable found (substitute_pos ok.1 positive))
    rw [optimize]
    dsimp only
    split
    · rename_i again
      rw [step] at again
      cases again
    rename_i next' again
    rw [step] at again
    cases again
    exact ⟨final,Nat.le_trans (Nat.le_of_lt more) choices,Nat.le_trans keeps edits,no⟩

/-- No single change to an eligible shorter form can produce more
optional savings after the resulting range corrections, within the
original budget and without paying for it in additional padding. -/
theorem locally_optimal {align j rs choices out}
    (ok : settle align j rs choices = .ok out) (pos : Saves choices) :
    ∃ s, s.output = out ∧ Stable align j rs s ∧
      ∀ e ∈ alternatives choices, 0 < e.saving →
        saving s.choices < saving (substitute s.choices e) →
        ∀ other, solve align j rs (substitute s.choices e) = .ok other →
          saving other.choices ≤ saving choices → saving s.edits ≤ saving other.edits →
          saving other.choices ≤ saving s.choices := by
  obtain ⟨s,chosen,done⟩ := bind_read ok
  cases done
  have cert : Stable align j rs s ∧ improvement (solve align j rs) choices s = none := by
    unfold optimizeFrom at chosen
    split at chosen
    · rename_i best first
      cases chosen
      obtain ⟨stable,_,_,last⟩ := optimized (stable first pos) choices
      exact ⟨stable,last⟩
    split at chosen
    · cases chosen
    split at chosen
    · rename_i original fallback
      cases chosen
      obtain ⟨stable,_,_,last⟩ := optimized (stable fallback (by simp [Saves])) choices
      exact ⟨stable,last⟩
    cases chosen
  refine ⟨s,rfl,cert.1,?_⟩
  intro e eligible positive smaller other found bound net
  apply Nat.le_of_not_gt
  intro gain
  have yes : trial (solve align j rs) (saving choices) s e = some other := by
    simp [trial,guard,positive,smaller,found,Except.toOption,gain,bound,net]
  have stop := cert.2
  unfold improvement at stop
  split at stop
  · omega
  have no := List.findSome?_eq_none_iff.mp stop e eligible
  rw [yes] at no
  cases no

theorem fixed_point {align j rs choices out}
    (ok : settle align j rs choices = .ok out) (pos : Saves choices) :
    ∃ last edits placed,
      padding j rs last = .ok edits ∧ resize edits j = .ok placed ∧
      last.filterMap (widen j placed edits) = last ∧
      let moved := rs.map (moveFixup j edits)
      materialize placed moved (fun r => encode align placed moved r) = .ok out := by
  obtain ⟨s,rfl,⟨_,placed,pads,moved,stable,encoded⟩,_⟩ := locally_optimal ok pos
  exact ⟨_,_,_,pads,moved,stable,encoded⟩

theorem settled {flags relax gp j rs out}
    (ok : (backend flags relax gp).relocate j rs = .ok out) :
    ∃ last edits placed,
      padding j rs last = .ok edits ∧ resize edits j = .ok placed ∧
      last.filterMap (widen j placed edits) = last ∧
      let moved := rs.map (moveFixup j edits)
      let align := if flags % 2 == 1 then 2 else 4
      materialize placed moved (fun r => encode align placed moved r) = .ok out :=
  fixed_point ok (initial_savings j rs relax gp)

end LinkReference.RiscV
