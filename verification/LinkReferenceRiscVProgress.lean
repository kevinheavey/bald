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

theorem fixed_point {align j rs choices out}
    (ok : settle align j rs choices = .ok out) (pos : Saves choices) :
    ∃ last edits placed,
      padding j rs last = .ok edits ∧ resize edits j = .ok placed ∧
      last.filterMap (widen j placed edits) = last ∧
      let moved := rs.map (moveFixup j edits)
      materialize placed moved (fun r => encode align placed moved r) = .ok out := by
  generalize h : saving choices = n
  induction n using Nat.strongRecOn generalizing choices with
  | ind n ih =>
    rw [settle] at ok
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
      exact ⟨_,_,_,aligns,layout,changed.resolve_right final,done⟩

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
