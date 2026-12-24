import BinRows
import PackedSums

/-! How large the binners make an output section, in the terms of the reference. -/
open Aeneas Aeneas.Std Result
open bald_layout_bin_serial
open bald_layout_merge_types (OutputSection)
open StoreInput
open LinkObjects (Part)
namespace BinFills

private theorem widest : ∀ (xs : List Nat) (n : Nat), xs.foldl max n = n ∨ xs.foldl max n ∈ xs := by
  intro xs
  induction xs with
  | nil => exact fun _ => .inl rfl
  | cons x xs ih =>
    intro n
    rw [List.foldl_cons]
    rcases ih (max n x) with eq|m
    · rw [eq]
      rcases Nat.le_total n x with le|le
      · rw [Nat.max_eq_right le]; exact .inr List.mem_cons_self
      · rw [Nat.max_eq_left le]; exact .inl rfl
    · exact .inr (List.mem_cons_of_mem _ m)

/-- **An output section of the binners is as large as its parts need**, also after its inputs were put into another order. -/
theorem fills {kind : Item → Std.U32} {s : OutputSection} {mine sorted : List Place} {meant : Place → Part} {size : Nat} (h : Holds kind s mine)
    (some_ : mine ≠ []) (means : ∀ a ∈ mine, BinRows.Means a.1 (meant a)) (same : sorted.Perm mine)
    (packed : size = (RunPacking.pack 0 (sorted.map (·.1.item))).2) : PackedSums.Fills size s.align.val (sorted.map meant) 0 where
  room := by
    have : sorted.map (·.1.item) = (sorted.map meant).map fun p => ⟨max 1 p.alignment,p.size⟩ := by
      rw [List.map_map]
      refine List.map_congr_left fun a m => ?_
      have means := means a (same.mem_iff.mp m)
      show RunPacking.Item.mk _ _ = _
      rw [means.align,means.room]; rfl
    rw [packed,this]
    exact Nat.le_refl _
  wide := by
    have near : ∃ a ∈ mine, s.align.val ≤ a.1.align.val := by
      rw [h.align]
      rcases widest (mine.map (·.1.align.val)) 1 with eq|m
      · obtain ⟨a,m⟩ := List.exists_mem_of_ne_nil mine some_
        refine ⟨a,m,?_⟩
        rw [eq,(means a m).align]
        exact Nat.le_max_left ..
      · obtain ⟨a,m,eq⟩ := List.mem_map.mp m
        exact ⟨a,m,Nat.le_of_eq eq.symm⟩
    obtain ⟨a,m,le⟩ := near
    exact .inl ⟨meant a,List.mem_map_of_mem (same.mem_iff.mpr m),(means a m).align ▸ le⟩

/-- Different output sections hold different inputs. -/
theorem once (all : List Place) : ∀ {ks : List Nat}, ks.Nodup → (ks.flatMap fun k => all.filter (·.2.1 == k)).Subperm all := by
  have apart (k : Nat) (ks : List Nat) (new : k ∉ ks) : ∀ xs : List Place,
      (xs.filter (·.2.1 == k) ++ xs.filter (ks.contains ·.2.1)).Perm (xs.filter ((k :: ks).contains ·.2.1)) := by
    intro xs
    induction xs with
    | nil => exact .refl _
    | cons x xs ih =>
      by_cases eq : x.2.1 = k
      · have no : ks.contains x.2.1 = false := by simpa [eq] using new
        simp only [List.filter_cons,List.contains_cons,eq,beq_self_eq_true,Bool.true_or,↓reduceIte,eq ▸ no,Bool.false_eq_true] at ih ⊢
        exact ih.cons x
      · have no : (x.2.1 == k) = false := beq_eq_false_iff_ne.mpr eq
        simp only [List.filter_cons,List.contains_cons,no,Bool.false_or,Bool.false_eq_true,↓reduceIte] at ih ⊢
        split
        · exact List.perm_middle.trans (ih.cons x)
        · exact ih
  intro ks nodup
  have all_ : (ks.flatMap fun k => all.filter (·.2.1 == k)).Perm (all.filter (ks.contains ·.2.1)) := by
    induction ks with
    | nil => simp
    | cons k ks ih =>
      obtain ⟨new,rest⟩ := List.nodup_cons.mp nodup
      exact ((ih rest).append_left _).trans (apart k ks new all)
  exact all_.subperm.trans List.filter_sublist.subperm

#print axioms fills
#print axioms once
end BinFills
