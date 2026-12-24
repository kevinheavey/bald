import LinkObjects
import RunPacking
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Ring.Nat

/-! Output sections are no larger than their parts, the padding between those, and what Bald adds. -/
open LinkObjects
namespace PackedSums

/-- Packed inputs take their rooms, and less than its alignment before each. -/
theorem packed_end : ∀ (n : Nat) (xs : List RunPacking.Item), (∀ x ∈ xs, 0 < x.align) →
    (RunPacking.pack n xs).2 ≤ n + (xs.map fun x => x.room + x.align).sum := by
  intro n xs
  induction xs generalizing n with
  | nil => intro _; simp [RunPacking.pack]
  | cons x xs ih =>
    intro pos
    have here := pos x List.mem_cons_self
    have next := ih (RunPacking.up x.align n + x.room) fun y m => pos y (List.mem_cons_of_mem _ m)
    have near := (RunPacking.up_spec here n).2.2
    simp only [RunPacking.pack,List.map_cons,List.sum_cons] at next ⊢
    omega

/-- What an output section holds: some parts, and tables that Bald makes. -/
structure Fills (size align : Nat) (ps : List Part) (table : Nat) : Prop where
  room : size ≤ (RunPacking.pack 0 (ps.map fun p => ⟨max 1 p.alignment,p.size⟩)).2 + table
  /-- The section has the largest alignment of its parts, or that of its table. -/
  wide : (∃ p ∈ ps, align ≤ max 1 p.alignment) ∨ align ≤ table

private theorem one_of {f : Part → Nat} {p : Part} : ∀ {ps : List Part}, p ∈ ps → f p ≤ (ps.map f).sum := by
  intro ps
  induction ps with
  | nil => intro h; cases h
  | cons q ps ih =>
    intro h
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp h with rfl|h
    · omega
    · have := ih h; omega

/-- The sizes and alignments of output sections, if each part lies in one of them. -/
theorem sums {rows : List (Nat × Nat)} {held : List (List Part × Nat)} {ps : List Part}
    (each : List.Forall₂ (fun s h => Fills s.1 s.2 h.1 h.2) rows held) (once : List.Subperm (held.flatMap (·.1)) ps) :
    (rows.map (·.1)).sum ≤ (ps.map fun p => 2 * p.size + max 1 p.alignment).sum + (held.map (·.2)).sum ∧
    (rows.map (·.2)).sum ≤ (ps.map fun p => max 1 p.alignment).sum + (held.map (·.2)).sum := by
  have both : (rows.map (·.1)).sum ≤ ((held.flatMap (·.1)).map fun p => 2 * p.size + max 1 p.alignment).sum + (held.map (·.2)).sum ∧
      (rows.map (·.2)).sum ≤ ((held.flatMap (·.1)).map fun p => max 1 p.alignment).sum + (held.map (·.2)).sum := by
    clear once
    induction each with
    | nil => simp
    | @cons s h rows held one _ ih =>
      simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append]
      have fits := packed_end 0 (h.1.map fun p => ⟨max 1 p.alignment,p.size⟩) fun x m => by
        obtain ⟨p,-,rfl⟩ := List.mem_map.mp m
        show 0 < max 1 p.alignment
        omega
      rw [List.map_map] at fits
      have twice : ∀ l : List Part, (l.map ((fun x : RunPacking.Item => x.room + x.align) ∘ fun p => ⟨max 1 p.alignment,p.size⟩)).sum ≤
          (l.map fun p => 2 * p.size + max 1 p.alignment).sum := by
        intro l
        induction l with
        | nil => simp
        | cons p l ih => simp only [List.map_cons,List.sum_cons,Function.comp] at ih ⊢; omega
      have := twice h.1
      have := one.room
      have wide : s.2 ≤ (h.1.map fun p => max 1 p.alignment).sum + h.2 := by
        rcases one.wide with ⟨p,m,le⟩|le
        · have := one_of (f := fun p => max 1 p.alignment) m; omega
        · omega
      omega
  obtain ⟨l,same,sub⟩ := once
  have less (f : Part → Nat) : ((held.flatMap (·.1)).map f).sum ≤ (ps.map f).sum := by
    rw [← (same.map f).sum_eq]
    exact (sub.map f).sum_le_sum fun _ _ => Nat.zero_le _
  have a := less fun p => 2 * p.size + max 1 p.alignment
  have b := less fun p => max 1 p.alignment
  omega

#print axioms sums
end PackedSums
