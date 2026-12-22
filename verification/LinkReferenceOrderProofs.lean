import LinkReferenceAttributes
import LinkReferenceCoalescing
import LinkReferencePackedProofs

/-! A live SHF_LINK_ORDER record names a retained owner. The ordinary
layout orders contributions by the owner's position, and the published
section header links back to an output containing the first owner. -/
namespace LinkReference.LinkOrder
open LinkObjects LinkPlan Packing Relr.Elf.Objects
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

variable {r : Request} {j : Job} {p : Part} {id : Nat} {b : ByteArray}

/-- Recover the physical sh_link as a file-qualified owner. -/
theorem source {inputs idx f s} (src : Origin inputs p idx b f s)
    (flag : s.flags &&& 0x80 ≠ 0) (owned : s.link ≠ 0) :
    p.block.linkOrder = some (s.link + LinkIndex.stride * idx) := by
  simp [(attributes src).order,orderedOwner,flag,owned]

theorem owner (ok : prepare r = .ok j) (mem : p ∈ j.parts) (assoc : p.block.linkOrder = some id) :
    ∃ q ∈ j.parts, q.block.id = id := by
  obtain ⟨_,_,parsed⟩ := prepared_inputs ok
  have hit := (parsed_plan parsed).owner _ mem _ assoc
  rw [lookup_oracle,← (parse_origin parsed).1,List.map_map] at hit
  exact List.mem_map.mp hit

private def before (ids : List Nat) (a b : Part) := decide (ownerKey ids a ≤ ownerKey ids b)

private theorem sorted (ps : List Part) :
    (linkedParts ps).Pairwise (fun a b => ownerKey (ownerOrder ps) a ≤ ownerKey (ownerOrder ps) b) := by
  let ids := ownerOrder ps
  have trans (a b c : Part) : before ids a b → before ids b c → before ids a c := by
    simp only [before,decide_eq_true_eq]
    exact Nat.le_trans
  have total (a b : Part) : before ids a b || before ids b a := by
    simpa only [before,Bool.or_eq_true,decide_eq_true_eq] using Nat.le_total (ownerKey ids a) (ownerKey ids b)
  dsimp only [linkedParts]
  split
  · simp
  · have h := List.pairwise_mergeSort trans total ((prioritize ps).filter isOrderedPart)
    simp only [before,decide_eq_true_eq] at h
    exact h

/-- Packed tables form one group per compatible class. Interleaving
ordinary sections in the input cannot disturb the order of its rows. -/
theorem ordered {ps : List Part} (mem : p ∈ ps) (fits : packable p) (flag : isOrderedPart p) :
    ∃ g ∈ ordinary ps, joins p g.first ∧
      g.parts = (linkedParts ps).filter (joins p) ∧
      g.parts.Pairwise (fun a b => ownerKey (ownerOrder ps) a ≤ ownerKey (ownerOrder ps) b) := by
  have empty : (plainParts ps).filter (joins p) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro q m same
    have plain := (List.mem_filter.mp m).2
    simp only [← join_order same,flag,Bool.not_true] at plain
    contradiction
  have hit : (linkedParts ps).filter (joins p) ∈
      ((ordinary ps).filter fun g => joins p g.first).map Group.parts := by
    rw [coalesced mem fits,arrangedInputs,List.filter_append,empty,List.nil_append]
    exact List.mem_cons_self
  obtain ⟨g,gm,same⟩ := List.mem_map.mp hit
  obtain ⟨inside,first⟩ := List.mem_filter.mp gm
  refine ⟨g,inside,first,same,?_⟩
  rw [same]
  exact (sorted ps).filter _

/-- In the final layout each table follows the positions of its owners,
including owners that are themselves link-order records. -/
theorem followed (ok : prepare r = .ok j) (plain : j.options.script = none) {g : Group}
    (mem : g ∈ ordinary j.parts) (flag : isOrderedPart g.first) :
    let keys := g.parts.map (ownerKey (((ordinary j.parts).flatMap Group.parts).map (·.block.id)))
    ∀ pair ∈ keys.zip keys.tail, pair.1 ≤ pair.2 := by
  have h := orderly ok
  have some : (ordinary j.parts).any (fun g => isOrderedPart g.first) = true :=
    List.any_eq_true.mpr ⟨g,mem,flag⟩
  simp only [Packing.orderly,plain,Option.isSome_none,Bool.false_or,validOrder,some,Bool.not_true,
    Bool.false_eq_true,ite_false,List.nil_append,List.all_eq_true] at h
  simpa only [flag,Bool.not_true,Bool.false_or,List.all_eq_true,decide_eq_true_eq] using h g mem

/-- Both section directory rows are in the emitted bytes. The index
in the first row is one-based, even with several owners in one output. -/
theorem header {i : Nat} {s : OutputSection} (ok : prepare r = .ok j) (image : Executable j b)
    (row : (outputs j)[i]? = some s) (assoc : s.placed.group.first.block.linkOrder = some id) :
    let h := OutputTables.allocatedHeader (linkedRow (outputs j) 0 s)
    readHeader b (outputTables j).decoded (i+1) = .ok (h.name,h.sectionAt (i+1),h.addr,h.alignment) ∧
      ∃ k t, (outputs j)[k]? = some t ∧ (h.sectionAt (i+1)).link = k+1 ∧
        (∃ q ∈ t.placed.group.parts, q.block.id = id) ∧
        let d := OutputTables.allocatedHeader (linkedRow (outputs j) 0 t)
        readHeader b (outputTables j).decoded (k+1) = .ok (d.name,d.sectionAt (k+1),d.addr,d.alignment) := by
  intro h
  refine ⟨read_header ok image (allocated_row row),?_⟩
  have first : s.placed.group.first ∈ j.parts := by
    apply (design j).perm.mem_iff.mp
    rw [← output_groups]
    exact List.mem_flatMap.mpr ⟨s.placed.group,List.mem_map_of_mem (List.mem_of_getElem? row),List.mem_cons_self⟩
  obtain ⟨q,member,eq⟩ := owner ok first assoc
  obtain ⟨slot,m,rfl⟩ := slot_for member
  let pred := fun x : Nat × OutputSection => x.2.placed.group.parts.any fun p => p.block.id == id
  have found : ((outputs j).indexed.find? pred).isSome := by
    refine List.find?_isSome.mpr ⟨(slot.index,slot.output),?_,?_⟩
    · exact List.mk_mem_indexed_iff_getElem?.mpr (slot_section m).1
    exact List.any_eq_true.mpr ⟨_,slot_member m,beq_iff_eq.mpr eq⟩
  obtain ⟨⟨k,t⟩,hit⟩ := Option.isSome_iff_exists.mp found
  have target := List.mk_mem_indexed_iff_getElem?.mp (List.mem_of_find?_eq_some hit)
  refine ⟨k,t,target,?_,?_,read_header ok image (allocated_row target)⟩
  · change linkIndex (outputs j) 0 s = k+1
    simp only [pred] at hit
    simp [linkIndex,assoc,hit]
  simpa only [pred,List.any_eq_true,beq_iff_eq] using List.find?_some hit

end LinkReference.LinkOrder
