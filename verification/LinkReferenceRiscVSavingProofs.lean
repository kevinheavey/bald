import LinkReferenceRiscVProgress

/-! Bound the savings of one solved RV64 instruction layout by the
capacities of its original rows. Count every ALIGN reservation once,
even when reservation order differs from relocation order. -/
namespace LinkReference.RiscV.GotRelax
open Arch LinkObjects LinkPlan Relr.Elf RelaxSearch

private theorem sum_perm {xs ys : List α} (p : xs.Perm ys) (f : α → Nat) :
    (xs.map f).sum = (ys.map f).sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.map_cons,List.sum_cons]; omega
  | trans _ _ a b => exact a.trans b

private theorem padding_limit (rows : List Fixup) (es : List Edit) :
    saving (forecast rows es) ≤ saving es + (rows.map Fixup.width).sum := by
  induction rows generalizing es with
  | nil => simp [forecast]
  | cons r rows ih =>
    rw [show forecast (r :: rows) es = forecast rows (padEdit es r :: es) from rfl]
    apply Nat.le_trans (ih _)
    simp only [saving,List.map_cons,List.sum_cons,Edit.saving,padEdit]
    omega

private theorem row_limit (j : Job) (rs : List Fixup) (gp : Bool) (rows : List Fixup) :
    saving (rows.filterMap (candidate j rs gp)) +
      ((rows.filter (·.code == 43)).map Fixup.width).sum ≤ (rows.map capacity).sum := by
  induction rows with
  | nil => simp [saving]
  | cons r tail ih =>
    have h : saving ((r :: tail).filterMap (candidate j rs gp)) ≤
        maxEdit r + saving (tail.filterMap (candidate j rs gp)) := by
      rw [List.filterMap_cons]
      cases ok : candidate j rs gp r with
      | none => exact Nat.le_add_left _ _
      | some e =>
        have bound := candidate_saving ok
        simpa [saving] using Nat.add_le_add_right bound (saving (tail.filterMap (candidate j rs gp)))
    have eq : (((r :: tail).filter (·.code == 43)).map Fixup.width).sum =
        (if r.code == 43 then r.width else 0) + ((tail.filter (·.code == 43)).map Fixup.width).sum := by
      by_cases align : r.code == 43 <;> simp [align]
    rw [eq, List.map_cons, List.sum_cons]
    unfold capacity at *
    omega

def Preserves (base : Backend) :=
  ∀ j rs out, base.relocate j rs = .ok out →
    footprint out ≤ footprint j ∧ footprint j ≤ footprint out + (rs.map capacity).sum

theorem preserves (flags relax gp) : Preserves (backend flags relax gp) := by
  intro j rs out linked
  let available := if relax then rs.filterMap (candidate j rs gp) else []
  change settle (if flags % 2 == 1 then 2 else 4) j rs available = .ok out at linked
  obtain ⟨s,selected,done⟩ := bind_read linked
  cases done
  obtain ⟨es,plan,ok⟩ := (exact_search _ _ _ _).1 s (by rw [selected]; rfl)
  obtain ⟨_,edits,bytes,_⟩ := solve_result ok
  have choices := (forecast_bound (rows := []) (by simp) plan).2
  rw [List.append_nil] at choices
  have order : (ordered available).Perm available := List.mergeSort_perm ..
  have pads : (padRows rs).Perm (rs.filter (·.code == 43)) := List.mergeSort_perm ..
  have limit := row_limit j rs gp rs
  have h : saving (ordered available) ≤ saving (rs.filterMap (candidate j rs gp)) := by
    unfold saving
    rw [sum_perm order]
    unfold available
    split <;> simp
  have maxPad := padding_limit (padRows rs) es
  rw [sum_perm pads] at maxPad
  rw [edits] at bytes
  constructor <;> omega

/-- In particular the original fixed-width case permits no savings. -/
theorem fixed_size {base j rs out} (law : Preserves base)
    (fixed : rs.all fixedWidth) (linked : base.relocate j rs = .ok out) :
    footprint out = footprint j := by
  have zero : (rs.map capacity).sum = 0 := by
    clear linked
    induction rs with
    | nil => rfl
    | cons r tail ih =>
      simp only [List.all_cons,Bool.and_eq_true] at fixed
      have notAlign : r.code ≠ 43 := by
        have h := fixed.1
        simp only [fixedWidth,Bool.and_eq_true,bne_iff_ne] at h
        exact h.1
      rw [List.map_cons,List.sum_cons,ih fixed.2]
      simp [capacity,maxEdit,fixed.1,notAlign]
  have le := law _ _ _ linked
  omega

end LinkReference.RiscV.GotRelax
