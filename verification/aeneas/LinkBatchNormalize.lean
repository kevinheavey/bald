import LinkBatchDeclarations

/-! The two catalogs agree after native COMMON allocation. The stream
fed into the Rust selector still contains the unmodified type bits. -/
open Aeneas Aeneas.Std Result LinkResolve LinkObjects
namespace LinkReference.Selection
open Interleaved
set_option maxHeartbeats 2400000

private theorem ordinary_canonical (ds : List Defn) :
    ordinaryDefs (ds.map canonical) = ordinaryDefs ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    unfold ordinaryDefs at ih ⊢
    cases h : d.common <;> simp [canonical,h,ih]

private theorem total_canonical (ds : List Defn) :
    total (ds.map canonical) = total ds := by
  have req (k : Nat) : requests (ds.map canonical) k = (requests ds k).map canonical := by
    induction ds with
    | nil => rfl
    | cons d ds ih =>
      unfold requests at ih ⊢
      cases h : d.common <;> by_cases key : d.key = k <;> simp [canonical,h,key,ih]
  have step : (fun p d => merge p (canonical d)) = merge := by
    funext p d
    unfold canonical
    split <;> rfl
  have sectionId (d : Defn) : (canonical d).sectionId = d.sectionId := by
    unfold canonical
    split <;> rfl
  funext item
  rw [total,total,req,List.foldlM_map,step]
  simp only [List.all_map,Function.comp_def,sectionId]

theorem normalized_types (ds : List Defn) :
    normalize (ds.map canonical) = normalize ds := by
  have same (d : Defn) : (canonical d).common.map ((canonical d).key, ·) =
      d.common.map (d.key, ·) := by unfold canonical; split <;> rfl
  simp only [normalize,allocate,ordinary_canonical,total_canonical,List.filterMap_map,
    Function.comp_def,same]

theorem native_catalog {r : Request} {j : Job} (ready : prepare r = .ok j) (host : Binding.InMemory r) :
    ∃ ds, catalog (Batch.nativeDefinitions r) j.source.input = ok (ds,surviving j.source.input) ∧
      ds.map canonical = unmasked j.source.input := by
  obtain ⟨ds,read,eq⟩ := Batch.native_definitions ready host
  refine ⟨ds,?_,eq⟩
  rw [catalog,load_ok,bind_ok,read,bind_ok,← normalized_types,eq,normalize_ok ready,bind_ok]

end LinkReference.Selection
