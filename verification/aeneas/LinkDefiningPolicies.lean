import LinkDefiningState

/-! With no GNU unique definitions for this name, both Rust policies
return the same Global even before canonicalizing COMMON types. -/
open Aeneas Aeneas.Std Result LinkResolve LinkObjects
open LinkReference.Extracted LinkReference.Interleaved
namespace LinkReference.Defining
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private theorem fresh (p : Inputs) (k : Nat) (ds : List Defn) :
    (rawAfter p k ds).2.2.unique = 0#u8 := by
  unfold rawAfter represent
  split
  · rfl
  · unfold image
    split <;> rfl

theorem strict (p : Inputs) (k : Nat) (before ds : List Defn)
    (fit : Bounded (before ++ ds) k)
    (plain : ∀ d ∈ Selector.rows ds k, d.binding ≠ 10) :
    lldReplay p k ds (rawAfter p k before) = ok (rawAfter p k (before ++ ds)) := by
  induction ds generalizing before with
  | nil => simp [lldReplay]
  | cons d ds ih =>
    have rest := ih (before ++ [d]) (by simpa using fit) (by
      intro x m
      apply plain
      exact List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_filter.mp m).1,(List.mem_filter.mp m).2⟩)
    rw [List.append_assoc,List.singleton_append] at rest
    have prior : Bounded before k := by
      intro x m
      apply fit
      simp [Selector.rows] at m ⊢
      exact .inl m
    have current : d.key = k → Selector.Fits (canonical d) := fun key =>
      fit d (List.mem_filter.mpr ⟨by simp, by simp [key]⟩)
    have next := raw_step p k before d prior current
    rw [lldReplay]
    by_cases key : d.key = k
    · rw [ite_eq_left key] at next ⊢
      have ordinary := plain d (List.mem_filter.mpr ⟨List.mem_cons_self,by simp [key]⟩)
      rw [plain_update _ _ _ (fresh p k before) ordinary,next,bind_ok,rest]
    · rw [ite_eq_right key] at next ⊢
      rw [next,bind_ok,rest]

variable {ds : List Defn} {k : Nat} {j : Job}

theorem raw_strict (p : Inputs) (fit : Bounded ds k)
    (source : ds.map canonical = unmasked j.source.input) (plain : Batch.OrdinaryName j k) :
    lldReplay p k ds (false,false,start p.initial) = ok (rawAfter p k ds) := by
  have same : ∀ d ∈ Selector.rows ds k, d.binding ≠ 10 := by
    intro d m
    have mem : canonical d ∈ Selector.rows (unmasked j.source.input) k := by
      rw [← source,row_map]
      exact List.mem_map_of_mem m
    have yes := plain _ mem
    cases h : d.common <;> simpa [canonical,h] using yes
  have run := strict p k [] ds (by simpa using fit) same
  rw [List.nil_append] at run
  exact run

end LinkReference.Defining
