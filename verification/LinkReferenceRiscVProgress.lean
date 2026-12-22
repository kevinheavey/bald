import LinkReferenceRiscVWindowProofs
import LinkReferenceRelaxWidths

/-! The decreasing measure counts only optional shortening. Every change
to an outstanding choice strictly decreases that measure. On success,
the final pass is a fixed point for the actual reflowed addresses. -/
namespace LinkReference.RiscV
open Arch LinkObjects LinkPlan Relr.Elf RelaxSearch

def Saves (choices : List Edit) := ∀ e ∈ choices, 0 < e.saving

theorem initial_savings (j : Job) (rs : List Fixup) (relax gp : Bool) :
    Saves (if relax then rs.filterMap (candidate j rs gp) else []) := by
  intro e mem
  split at mem
  · obtain ⟨_,_,picked⟩ := List.mem_filterMap.mp mem
    unfold candidate eligible at picked
    split at picked <;> try contradiction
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

def Stable (align : Nat) (j : Job) (rs : List Fixup) (s : Solution) : Prop :=
  Saves s.choices ∧ ∃ placed,
    padding j rs s.choices = .ok s.edits ∧ resize s.edits j = .ok placed ∧
    s.choices.filterMap (widen j placed s.edits) = s.choices ∧
    let moved := rs.map (moveFixup j s.edits)
    materialize placed moved (fun r => encode align placed moved r) = .ok s.output

theorem solve_result {align j rs choices s}
    (ok : solve align j rs choices = .ok s) :
    s.choices = choices ∧ s.edits = forecast (padRows rs) choices ∧
    footprint s.output + saving s.edits = footprint j ∧ (Saves choices → Stable align j rs s) ∧
    (windows j rs).all (·.fits s.edits) := by
  obtain ⟨edits,pads,step⟩ := bind_read ok
  obtain ⟨_,_,step⟩ := bind_read step
  obtain ⟨placed,place,step⟩ := bind_read step
  obtain ⟨_,unchanged,step⟩ := bind_read step
  obtain ⟨out,encoded,step⟩ := bind_read step
  obtain ⟨_,_,step⟩ := bind_read step
  obtain ⟨_,_,step⟩ := bind_read step
  obtain ⟨_,_,step⟩ := bind_read step
  obtain ⟨_,bytes,step⟩ := bind_read step
  obtain ⟨_,inRange,last⟩ := bind_read step
  cases last
  simp only [need,beq_iff_eq] at unchanged bytes
  split at unchanged <;> try contradiction
  rename_i same
  split at bytes <;> try contradiction
  rename_i size
  refine ⟨rfl,pad_result pads,size,fun pos => ⟨pos,placed,pads,place,?_,encoded⟩,
    encoded_windows (checked inRange) encoded⟩
  exact (progress j placed edits pos).2.resolve_right (Nat.not_lt_of_ge (Nat.le_of_eq same.symm))

/-- A fixed transfer in a shortened contribution reaches exactly
the moved original destination, even across multiple edits. -/
theorem fixed_edges {align j rs choices s b xs e}
    (ok : solve align j rs choices = .ok s)
    (part : b ∈ Implicit.bounds j rs) (known : b.edges = some xs) (edge : e ∈ xs)
    (changed : shift s.edits b.owner b.size ≠ b.size) :
    (↑(shift s.edits b.owner e.start) : Int) + e.delta =
      ↑(shift s.edits b.owner e.target.toNat) := by
  obtain ⟨_,edits,_,_⟩ := solve_result ok
  obtain ⟨es,pads,step⟩ := bind_read ok
  obtain ⟨_,safe,_⟩ := bind_read step
  have same : s.edits = es := edits.trans (pad_result pads).symm
  rw [same] at changed ⊢
  simp only [need] at safe
  split at safe <;> try contradiction
  rename_i check
  simp only [Implicit.stable,Bool.and_eq_true] at check
  have fields := List.all_eq_true.mp check.2 b part
  simp [changed,known] at fields
  exact (of_decide_eq_true (fields e edge)).2.2.symm

private theorem forecasts (align j rs) : Forecasts (solve align j rs) rs := by
  intro choices s ok
  obtain ⟨same,edits,_⟩ := solve_result ok
  exact ⟨same,edits⟩

theorem widths_bounded (align j rs) :
    (widths (solve align j rs) (padRows rs) (windows j rs)).Bounded :=
  forecast_widths (forecasts align j rs) (windows j rs) fun _ _ ok =>
    (solve_result ok).2.2.2.2

private theorem positive {e : Edit} {o : Option Edit} (mem : o ∈ e.alternatives)
    (yes : 0 < e.saving) {xs} (acc : Saves xs) : Saves (add o xs) := by
  have cons (a : Edit) (good : 0 < a.saving) : Saves (a::xs) := by
    intro b mem
    rcases List.mem_cons.mp mem with rfl|tail
    · exact good
    exact acc b tail
  unfold Edit.alternatives at mem
  split at mem
  · rename_i h
    simp at h mem
    rcases mem with rfl|rfl|rfl
    · exact cons _ yes
    · exact cons _ (by simp [Edit.saving,h])
    exact acc
  split at mem
  · rename_i h
    simp at h mem
    rcases mem with rfl|rfl|rfl
    · exact cons _ yes
    · exact cons _ (by simp [Edit.saving]; omega)
    exact acc
  simp at mem
  rcases mem with rfl|rfl
  · exact cons _ yes
  exact acc

theorem plan_saves {rows acc result} (plan : Plan Edit.alternatives rows acc result)
    (pos : Saves rows) (initial : Saves acc) : Saves result := by
  induction plan with
  | leaf => exact initial
  | step mem _ ih =>
    exact ih (fun x h => pos x (List.mem_cons_of_mem _ h))
      (positive mem (pos _ (by simp)) initial)

theorem exact_search (align j rs available) :
    (widths (solve align j rs) (padRows rs) (windows j rs)).Best
      (fun s => ∃ choices, Allowed available choices ∧ solve align j rs choices = .ok s)
      (optimizeFrom (solve align j rs) rs available (windows j rs)).toOption :=
  width_search (forecasts align j rs) available (windows j rs) fun _ _ ok =>
    (solve_result ok).2.2.2.2

/-- A feasible combination implies success even when neither the original
nor the shortest layout works. -/
theorem complete {align j rs available choices s}
    (plan : Allowed available choices) (ok : solve align j rs choices = .ok s) :
    ∃ out, settle align j rs available = .ok out := by
  obtain ⟨best,chosen,_⟩ := (exact_search align j rs available).2 s ⟨choices,plan,ok⟩
  cases h : optimizeFrom (solve align j rs) rs available (windows j rs) with
  | error => simp [h,Except.toOption] at chosen
  | ok result => exact ⟨result.output,by simp [settle,h,Bind.bind,Except.bind,pure,Except.pure]⟩

/-- Every checked assignment has at least as many bytes as the selected
one. At equal size, the selected plan saves at least as many instruction
bytes. The comparison includes every simultaneous choice of widths. -/
theorem globally_optimal {align j rs choices out}
    (ok : settle align j rs choices = .ok out) (pos : Saves choices) :
    ∃ s, s.output = out ∧ Stable align j rs s ∧ Allowed choices s.choices ∧
      footprint out + saving s.edits = footprint j ∧
      ∀ other t, Allowed choices other → solve align j rs other = .ok t →
        footprint out ≤ footprint t.output ∧
        (footprint out = footprint t.output → saving other ≤ saving s.choices) := by
  obtain ⟨s,chosen,done⟩ := bind_read ok
  cases done
  obtain ⟨sound,best⟩ := exact_search align j rs choices
  rw [chosen] at sound best
  obtain ⟨es,plan,linked⟩ := sound s rfl
  obtain ⟨same,_,size,stable,_⟩ := solve_result linked
  have good : Saves (ordered choices) := by
    simpa [Saves,ordered] using pos
  refine ⟨s,rfl,stable (plan_saves plan good (by simp [Saves])),same.symm ▸ plan,size,?_⟩
  intro other t valid encoded
  obtain ⟨w,eq,le⟩ := best t ⟨other,valid,encoded⟩
  change some s = some w at eq
  cases eq
  obtain ⟨same',_,size',_⟩ := solve_result encoded
  change RelaxSearch.covers s.score t.score = true at le
  simp [RelaxSearch.covers,Solution.score,same'] at le
  omega

theorem fixed_point {align j rs choices out}
    (ok : settle align j rs choices = .ok out) (pos : Saves choices) :
    ∃ last edits placed,
      padding j rs last = .ok edits ∧ resize edits j = .ok placed ∧
      last.filterMap (widen j placed edits) = last ∧
      let moved := rs.map (moveFixup j edits)
      materialize placed moved (fun r => encode align placed moved r) = .ok out := by
  obtain ⟨s,rfl,⟨_,placed,pads,moved,stable,encoded⟩,_⟩ := globally_optimal ok pos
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
