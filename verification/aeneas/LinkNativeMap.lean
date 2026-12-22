import LinkNativeLoads

/-! Associate the computed offsets with the output section numbers
in directory order. The reference placement is used only to prove
the result, never to calculate the offsets. -/
open Aeneas Aeneas.Std Result
open LinkObjects LinkPlan LinkReference.Packing
namespace LinkReference.Native
set_option maxHeartbeats 2000000

structure SectionMap where
  bases : List Nat
  entries : List Entry

def build (j : Job) : Result SectionMap := do
  let ss ← sectionsFor j
  ok ⟨ss.map Section.addr,ss.flatMap Section.entries⟩

def reference (s : Slot) := describe s.output.placed.addr s.index s.piece

theorem built {j : Job} (scope : Supported j) :
    build j = ok ⟨(outputs j).map (·.placed.addr),(slots j).map reference⟩ := by
  rw [build,sectionsFor_ok scope,bind_ok]
  have bases : ((outputs j).indexed.map fun x => describeSection (x.1,x.2.placed)).map Section.addr =
      (outputs j).map (·.placed.addr) := by
    have eq := congrArg (List.map fun s : OutputSection => s.placed.addr)
      (List.indexed_map_snd (outputs j))
    simpa only [List.map_map,Function.comp_def,describeSection] using eq
  rw [bases]
  simp [slots,List.flatMap_map,List.map_flatMap,members,describeSection,reference,
    List.map_map,Function.comp_def]

/-- A foreign or stripped image need not use the reference's packing.
When its layout differs, keep the per-input projection. -/
def mapFor (j : Job) (l : Layout) : SectionMap :=
  if l = layout j then
    match (build j).match with
    | .ok t => t
    | _ => ⟨[],[]⟩
  else ⟨[],[]⟩

def SectionMap.Valid (t : SectionMap) (l : Layout) : Prop :=
  t.bases.length ≤ 0xfffffffb ∧ ∀ e ∈ t.entries, ∃ addr,
    t.bases[e.output]? = some addr ∧ addr + e.offset = (atId l e.id).address

variable {r : Request} {j : Job} {l : Layout} {out : ByteArray}

theorem valid (ready : prepare r = .ok j) (image : Implements j l out) :
    (mapFor j l).Valid l := by
  by_cases same : l = layout j
  · subst l
    have scope := supported ready
    simp only [mapFor,ite_true,built scope,SectionMap.Valid]
    refine ⟨?_,?_⟩
    · change ((outputs j).map (·.placed.addr)).length ≤ 0xfffffffb
      rw [List.length_map]
      have count : (outputTables j).count < 2^32 :=
        of_decide_eq_true ((Bool.and_eq_true ..).mp scope.2.1.2.1).1
      simp only [OutputTables.count,outputTables,allocatedRows,List.length_append,List.length_map] at count
      omega
    intro e mem
    obtain ⟨s,hit,rfl⟩ := List.mem_map.mp mem
    refine ⟨s.output.placed.addr,?_,?_⟩
    · change ((outputs j).map _)[s.index]? = _
      rw [List.getElem?_map,(slot_section hit).1]; rfl
    · change _ + (s.piece.addr - s.output.placed.addr) = (atId (layout j) s.part.block.id).address
      rw [address image.2.placed hit]
      exact Nat.add_sub_of_le (slot_bounds hit).1
  · simp [mapFor,same,SectionMap.Valid]

private theorem byId {entries : List Entry} (unique : (entries.map Entry.id).Nodup)
    {x : Entry} (m : x ∈ entries) : entries.find? (fun r => r.id == x.id) = some x := by
  induction entries with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.map_cons,List.nodup_cons] at unique
    rcases List.mem_cons.mp m with rfl | t
    · simp
    have ne : y.id ≠ x.id := fun eq => unique.1 (eq.symm ▸ List.mem_map_of_mem t)
    simpa [List.find?_cons,ne] using ih unique.2 t

/-- Every selected contribution uses its actual packed index and offset.
This rules out taking the fallback for live inputs in a reference link. -/
theorem packed (ready : prepare r = .ok j) (image : Implements j (layout j) out)
    {s : Slot} (hit : s ∈ slots j) :
    (mapFor j (layout j)).entries.find? (fun r => r.id == s.part.block.id) = some (reference s) := by
  simp only [mapFor,ite_true,built (supported ready)]
  apply byId (x := reference s) _ (List.mem_map_of_mem hit)
  rw [List.map_map]
  exact (List.nodup_append.mp (distinct_ids image.2.placed)).1

end LinkReference.Native
