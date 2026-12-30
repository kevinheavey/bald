import PairLoads
import ShadeNotes

/-! What Bald notes before the scan for the link in `PairWitness`: the library is the first file with both names, and stands in a group with the archives. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open bald_resolve_extract_pipeline.bald_resolve_extract_shadows (DsoShadows)
open LinkResolve (Object Provides)
namespace PairWitness
open DrainRun
open ProviderPick (label)
open ScanWitness (vec)

def noted_first : DsoShadows where
  original_ir := ⟨[]⟩
  plugin_inputs := ⟨[]⟩
  native_plugin_references := ⟨[]⟩
  plugin_version_aliases := ⟨[]⟩
  codegen_version_aliases := ⟨[]⟩
  first_read_libraries := ⟨[]⟩
  first := ⟨[(1#usize, 4#usize), (2#usize, 4#usize)]⟩
  after_group := ⟨[]⟩
  active_inputs := vec []
  regular := ⟨[]⟩
  lto_objects := ⟨0#usize, 0#usize⟩
  lto_references := ⟨[]⟩
  codegen := ⟨[]⟩
  needed := ⟨[]⟩

theorem starts_are : ScanVisits.startOf order 0 = 0 ∧ ScanVisits.startOf order 1 = 1 ∧ ScanVisits.startOf order 2 = 2 ∧ ScanVisits.startOf order 3 = 2 ∧ ScanVisits.startOf order 4 = 4 := first
theorem order_rows : ScanGrouped.Rows order where
  size := by rw [length_.1, length_.2]
  up i j le hj := by
    have hj : j < 5 := by change j < order.rank.val.length at hj; rwa [length_.1] at hj
    exact Nat.le_of_eq ((ranks i (by omega)).trans (ranks j hj).symm)
  first i hi := by
    have hi : i < 5 := by change i < order.rank.val.length at hi; rwa [length_.1] at hi
    obtain ⟨h0, h1, h2, h3, h4⟩ := starts_are
    rcases five_files hi with rfl | rfl | rfl | rfl | rfl <;> omega
  whole i k hi low high := by
    have hi : i < 5 := by change i < order.rank.val.length at hi; rwa [length_.1] at hi
    obtain ⟨h0, h1, h2, h3, h4⟩ := starts_are
    rcases five_files hi with rfl | rfl | rfl | rfl | rfl <;> rcases five_files (show k < 5 by omega) with rfl | rfl | rfl | rfl | rfl <;> omega

theorem lib_has {k : Nat} (h : k = 1 ∨ k = 2) : Provides k lib := by
  rcases h with rfl | rfl
  · exact ⟨ScanWitness.define 1, by simp [lib, ScanWitness.object], rfl⟩
  · exact ⟨ScanWitness.define 2, by simp [lib, ScanWitness.object], rfl⟩

/-- `grouped` lists the library for both names, and the calls of `note_group_shadow` write it down. -/
theorem shades_noted : ∃ it L G, DsoShadows.grouped noted_first order = ok it ∧ ShadeNotes.walk.Yields it L ∧
    ShadeNotes.notes ScanWitness.chosen L = ok { ScanWitness.chosen with group_shadows := G } ∧ ScanLate.Shades archives [] named units place G fun _ => True := by
  have both {u i : Std.Usize} (h : (u, i) ∈ noted_first.first.entries ∨ (u, i) ∈ noted_first.regular.entries) : (u.val = 1 ∨ u.val = 2) ∧ i = 4#usize := by
    rcases h with h | h
    · simp only [noted_first, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · simp [noted_first] at h
  refine ShadeNotes.shades_exact (late (used := fun _ => True)).lies seated (starts_at).sub order_rows (fun _ _ _ h h' => (both (.inl h)).2.trans (both (.inl h')).2.symm)
    (fun k e u i he _ h => ?_) (fun _ d e _ _ he _ => ?_) (fun x h => ?_) rfl
  · obtain rfl := (both h).2
    exact ⟨lib, rfl, by simp, by simp, lib_has (by rcases entries he with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h])⟩
  · have known : d.ref.key = 1 ∨ d.ref.key = 2 := by rcases entries he with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
    have is : ShadeNotes.held noted_first.first (label e) = some 4#usize := by
      rcases entries he with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · rw [show label one = 1 from by decide]; simp [ShadeNotes.held, noted_first]
      · rw [show label two = 2 from by decide]; simp [ShadeNotes.held, noted_first]
    rw [is]
    refine ⟨fun i h => ?_, fun g mg _ has => ⟨4#usize, lib, rfl, rfl, .inl ?_⟩⟩
    · cases h
      exact ⟨lib, rfl, by simp, by simp, lib_has known⟩
    · rcases List.mem_cons.mp mg with rfl | mg
      · obtain ⟨x, hx, -⟩ := has; cases hx
      · exact (List.mem_singleton.mp mg).symm
  · rw [show x.2 = 4#usize from (both (u := x.1) (i := x.2) h).2]
    show 4 < order.rank.val.length
    rw [length_.1]; decide
#print axioms shades_noted
end PairWitness
