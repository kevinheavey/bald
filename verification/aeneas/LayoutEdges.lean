import EdgeStage

/-! The names at the ends of the code and the data, seen from every output section of an ordinary image, and not only from those with inputs. The claim about the
layout asks for this (`SystemLink.Stages.LayoutResult.known`). -/
open Aeneas Aeneas.Std Result
namespace LayoutEdges
open EdgeStage BaldStage
open LinkReference LinkPlan

variable {image after before : List Out} {a : Addresses} {start : Nat} {relro : Nat × Nat}

/-- Where the names have to be. A `.bss` that the file stores is left out of both, as `__bss_start` lies before it. -/
structure Edges (e : bald_layout_linker_names.ImageEdges) (image : List Out) : Prop where
  text : ∀ o ∈ image, code o → fin o ≤ e.exec_end.val
  data : ∀ o ∈ image, ¬zero o → writes o → ¬bss_ o → fin o ≤ e.file_backed_end.val ∧ fin o ≤ e.bss_start.val
  zeros : ∀ o ∈ image, zero o → writes o → bss_ o → e.file_backed_end.val ≤ o.addr.val ∧ e.bss_start.val ≤ o.addr.val
  last : ∀ o ∈ image, fin o ≤ e.end.val

theorem at_most (laid : LoadStage.Laid before after a start) (is : Image after image) (u : Usual image) {i j : Nat} {o p : Out}
    (le : i ≤ j) (x : image[i]? = some o) (y : image[j]? = some p) : fin o ≤ fin p := by
  rcases Nat.lt_or_eq_of_le le with lt|rfl
  · have := apart laid is u lt x y
    unfold fin at *; omega
  · cases x.symm.trans y; exact Nat.le_refl _

/-- The last section of the image ends last. -/
theorem last_most (laid : LoadStage.Laid before after a start) (is : Image after image) (u : Usual image) {last : Out} (at_ : image.getLast? = some last) :
    ∀ o ∈ image, fin o ≤ fin last := fun o mem => by
  obtain ⟨i,x⟩ := List.mem_iff_getElem?.mp mem
  rw [List.getLast?_eq_getElem?] at at_
  exact at_most laid is u (by have := (List.getElem?_eq_some_iff.mp x).1; omega) x at_

/-- **The names that Bald picks** are on the right side of every section. `Split` says what `prepare_globals` picks. -/
theorem sides (laid : LoadStage.Laid before after a start) (is : Image after image) (u : Usual image) {j : LinkObjects.Job} {e : bald_layout_linker_names.ImageEdges}
    {top : Nat} (ends : ∃ k o, LastCode image k ∧ image[k]? = some o ∧ e.exec_end.val = fin o) (split_ : Split e image j top)
    (empty_ : (∀ p ∈ j.parts, ¬Plain p) → ∀ o ∈ image, zero o → writes o → ¬bss_ o) : Edges e image := by
  obtain ⟨k,c,ends,x,eq⟩ := ends
  have text : ∀ o ∈ image, code o → fin o ≤ e.exec_end.val := fun o mo co => eq ▸ last_code laid is u ends x mo co
  cases split_ with
  | data first second reach =>
    obtain ⟨last,at_,-,-,lo,-⟩ := reach
    exact ⟨text,fun o mo z w b => ⟨(first o mo w).1 z b,(second o mo w).1 z b⟩,fun o mo z w b => ⟨(first o mo w).2 z b,(second o mo w).2 z b⟩,
      fun o mo => le_trans (last_most laid is u at_ o mo) lo⟩
  | @none last none_ at_ same low high round =>
    have most := last_most laid is u at_
    exact ⟨text,fun o mo _ _ _ => ⟨le_trans (most o mo) low,by rw [same]; exact le_trans (most o mo) low⟩,
      fun o mo z w b => absurd b (empty_ none_ o mo z w),fun o mo => by have := most o mo; omega⟩

#print axioms sides
end LayoutEdges
