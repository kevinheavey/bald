import LinkNativeRun

/-! Replay all the separate loads. The input is a list of permission
runs, before the reference assigns any output addresses or offsets. -/
open Aeneas Aeneas.Std Result LinkObjects LinkReference.Packing
namespace LinkReference.Native
set_option maxHeartbeats 2000000

def loadsFrom : Nat → Nat → Nat → List Run → Result (List Section)
  | _, _, _, [] => ok []
  | k, n, f, r :: rs => do
    let ss ← emit k n r.groups
    let next ← advanceLoad f r.first.perm ss rs
    let rest ← loadsFrom (k + ss.length) next.1 next.2 rs
    ok (ss ++ rest)

private theorem loadsFrom_ok {j : Job} (scope : Supported j) (k n f : Nat) (runs : List Run)
    (pre : f ≤ n) (inside : ∀ r ∈ allocate n f runs, r ∈ regions j) :
    loadsFrom k n f runs =
      ok ((((allocate n f runs).flatMap Region.sections).indexedFrom k).map describeSection) := by
  induction runs generalizing k n f with
  | nil => rfl
  | cons a rs ih =>
    let r : Region := ⟨a,n,f⟩
    rw [allocate] at inside ⊢
    have hit : r ∈ regions j := inside _ List.mem_cons_self
    obtain ⟨step,mono⟩ := advanceLoad_ok scope hit k rs pre
    unfold Region.perm at step
    have more := ih (k + r.sections.length) _ _ mono
      (fun _ mem => inside _ (List.mem_cons_of_mem _ mem))
    have len : ((r.sections.indexedFrom k).map describeSection).length = r.sections.length := by
      simp [List.indexedFrom]
    change loadsFrom k r.cursor r.disk (r.run :: rs) = _
    rw [loadsFrom,emit_region scope hit,bind_ok,step,bind_ok,len,more,bind_ok]
    simp only [List.flatMap_cons,List.indexedFrom,List.zipIdx_append,List.map_append]
    rfl

def sectionsFor (j : Job) : Result (List Section) := do
  let rs := batches j
  let headers := headerEnd j
  let start ← separate 0#u32 0#u32 headers headers
  -- The provisional FILEHDR map puts the headers below the first
  -- payload page. Compute its base from the translated separation.
  let base := if j.options.declaredFileHdr && j.propertyBytes.isEmpty then origin - start.1 else origin
  loadsFrom 0 (base+start.1) start.2 rs

theorem sectionsFor_ok {j : Job} (scope : Supported j) :
    sectionsFor j = ok ((outputs j).indexed.map fun x => describeSection (x.1,x.2.placed)) := by
  have fits : beginAt j < Relr.Dynamic.Place.bound := by
    have h : headerBase j + beginAt j ≤ endAt j := (Packing.monotone ..).1
    have cap := scope.1
    unfold Relr.Dynamic.Place.bound
    omega
  have same : (outputs j).map OutputSection.placed = (regions j).flatMap Region.sections := by
    simp [outputs,Region.outputs,List.map_flatMap,Function.comp_def]
  have walk := loadsFrom_ok scope 0 (headerBase j+beginAt j) (beginAt j) (batches j)
    (Nat.le_add_left ..) (fun _ h => h)
  change loadsFrom _ _ _ _ = ok (((regions j).flatMap Region.sections).indexed.map describeSection) at walk
  rw [← same] at walk
  simp only [sectionsFor,separate_ok _ _ fits fits,bind_ok]
  simp only [List.indexed,List.indexedFrom,List.zipIdx_map,List.map_map] at walk ⊢
  exact walk

end LinkReference.Native
