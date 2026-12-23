import LinkReferenceDynamicWeak

namespace LinkReference.Dynamic
open Relr.Dynamic

namespace Batch

theorem selected (ds : List Relr.Elf.Objects.Symbol) (d : Relr.Elf.Objects.Symbol) :
    selectDefinition ds = some d ↔
      (strong d ∧ ∃ pre post, ds = pre ++ d::post ∧ ∀ x ∈ pre, strong x = false) ∨
      ((∀ x ∈ ds, strong x = false) ∧ ds.head? = some d) := by
  have first := List.find?_eq_some_iff_append (xs := ds) (p := strong) (b := d)
  have absent := List.find?_eq_none (l := ds) (p := strong)
  simp only [Bool.not_eq_true'] at first
  simp only [Bool.not_eq_true] at absent
  rw [← first,← absent]
  unfold selectDefinition
  cases ds.find? strong <;> simp

theorem mandatoryWins {imports mandatory : List Import} {i : Import}
    (h : i ∈ mandatory) : i ∉ weakOnly imports mandatory := by
  simp [weakOnly,h]

end Batch

end LinkReference.Dynamic
