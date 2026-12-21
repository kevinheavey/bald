import LinkNativeGroup

/-! Associate the computed offsets with the output section numbers
in directory order. The reference placement is used only to prove
the result, never to calculate the offsets. -/
open Aeneas Aeneas.Std Result
open LinkObjects LinkPlan LinkReference.Packing
namespace LinkReference.Native
set_option maxHeartbeats 2000000

def build : List (Nat × OutputSection) → Result (List Entry)
  | [] => ok []
  | (k,s) :: xs => do
    let head ← group k 0 s.placed.group.parts s.placed.group.padding
    let tail ← build xs
    ok (head ++ tail)

def reference (s : Slot) := describe s.output.placed.addr s.index s.piece

private theorem build_ok {j : Job} (scope : Supported j) (xs : List (Nat × OutputSection))
    (inside : ∀ pair ∈ xs, pair.2 ∈ outputs j) :
    build xs = ok ((xs.flatMap members).map reference) := by
  induction xs with
  | nil => rfl
  | cons pair xs ih =>
    obtain ⟨k,s⟩ := pair
    rw [build,section_ok scope k (s := s) (inside _ List.mem_cons_self),bind_ok,
      ih (fun p h => inside p (List.mem_cons_of_mem _ h)),bind_ok,List.flatMap_cons,List.map_append]
    simp [members,List.map_map,Function.comp_def,reference]

theorem built {j : Job} (scope : Supported j) :
    build (outputs j).indexed = ok ((slots j).map reference) := by
  apply build_ok scope
  rintro ⟨i,s⟩ hit
  exact List.mem_of_getElem? (List.mk_mem_indexed_iff_getElem?.mp hit)

structure SectionMap where
  bases : List Nat
  entries : List Entry

/-- A foreign or stripped image need not use the reference's packing.
When its layout differs, keep the per-input projection. -/
def mapFor (j : Job) (l : Layout) : SectionMap :=
  if l = layout j then
    match (build (outputs j).indexed).match with
    | .ok rows => ⟨(outputs j).map (·.placed.addr),rows⟩
    | _ => ⟨[],[]⟩
  else ⟨[],[]⟩

def SectionMap.Valid (t : SectionMap) (l : Layout) : Prop :=
  t.bases.length < 0xff00 ∧ ∀ e ∈ t.entries, ∃ addr,
    t.bases[e.output]? = some addr ∧ addr + e.offset = (atId l e.id).address

variable {r : Request} {j : Job} {l : Layout} {out : ByteArray}

theorem valid (ready : prepare r = .ok j) (image : Implements j l out) :
    (mapFor j l).Valid l := by
  by_cases same : l = layout j
  · subst l
    have scope := supported ready
    simp only [mapFor,ite_true,built scope,SectionMap.Valid]
    refine ⟨?_,?_⟩
    · change ((outputs j).map (·.placed.addr)).length < 0xff00
      rw [List.length_map]
      have := scope.2.1.2.1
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
