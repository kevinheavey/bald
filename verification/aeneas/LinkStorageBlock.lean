import LinkStorageValues

/-! Compose the actual block packer and the non-TLS value loop.
Look up the address of every retained piece through GlobalValues.get. -/
open Aeneas Aeneas.Std Result Relr.Dynamic.Place
open LinkObjects LinkReference.Packing
open LinkResolve (Common)
namespace LinkReference.Storage
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private theorem unique {ps : List Piece} {p q : Piece} (id : Index)
    (ids : (ps.map fun x => id x.part.block.id).Nodup)
    (left : p ∈ ps) (right : q ∈ ps) (same : id p.part.block.id = id q.part.block.id) : p = q := by
  induction ps with
  | nil => contradiction
  | cons head tail ih =>
    rw [List.map_cons,List.nodup_cons] at ids
    rcases List.mem_cons.mp left with rfl | l <;> rcases List.mem_cons.mp right with rfl | r
    · rfl
    · exact (ids.1 (List.mem_map.mpr ⟨q,r,same.symm⟩)).elim
    · exact (ids.1 (List.mem_map.mpr ⟨p,l,same⟩)).elim
    · exact ih ids.2 l r

private def empty : Offsets := .from [] (by simp)

/-- No precomputed offsets or values. The caller supplies distinct
global IDs in range, in the order chosen for this BSS block. -/
theorem block_values {r : Request} {j : Job} (ready : prepare r = .ok j)
    {allocated : List Common}
    (merged : Selection.allocate (LinkResolve.unmasked j.source.input) = ok allocated)
    (cs : List Common) (kept : cs ⊆ allocated)
    (id : Index) (v : Values)
    (ids : (cs.map (fun c => id c.defn.sectionId)).Nodup)
    (inside : ∀ c ∈ cs, (id c.defn.sectionId).val < v.val.length)
    (b x : Std.U64) (multiple : ∀ c ∈ cs, c.alignment ∣ b.val)
    (space : cs.length ≤ Std.Usize.max)
    (fits : finish (b.val+x.val) (cs.map (commonPart j.options)) [] < bound) :
    ∃ os y z w, CommonPack.pack_checked (block id cs space) x empty = ok (some (y,z),os) ∧
      CommonPack.assign_values v b os.slice = ok w ∧
      ∀ p ∈ place (b.val+x.val) (cs.map (commonPart j.options)) [], ∃ a,
        _root_.Slots.bald_resolve_types.GlobalValues.impl.get ⟨w⟩ (id p.part.block.id) = ok a ∧
        a.val = p.addr := by
  let pieces := place (b.val+x.val) (cs.map (commonPart j.options)) []
  obtain ⟨os,y,z,pack,data,_⟩ := packed ready merged cs kept id b.val multiple empty x
    (by simpa [empty] using space) fits
  have pairs : os.slice.val.map (fun q => (q.1,q.2.val)) = pieces.map (describe id b.val) := by
    simpa [entries,empty,alloc.vec.Vec.val,alloc.vec.Vec.from,pieces] using data
  have same : (pieces.map fun p => id p.part.block.id).Nodup := by
    have h := congrArg (List.map fun p : Part => id p.block.id)
      (preserved (b.val+x.val) (cs.map (commonPart j.options)) [])
    simp only [List.map_map,Function.comp_def] at h
    unfold pieces
    rw [h]
    exact ids
  have source {q : Offset} (m : q ∈ os.slice.val) :
      ∃ p ∈ pieces, id p.part.block.id = q.1 ∧ p.addr - b.val = q.2.val := by
    have has : (q.1,q.2.val) ∈ pieces.map (describe id b.val) := by
      rw [← pairs]
      exact List.mem_map_of_mem m
    simpa [describe] using List.mem_map.mp has
  have room : ∀ q ∈ os.slice.val, q.1.val < v.val.length ∧ b.val + q.2.val < bound := by
    intro q m
    obtain ⟨p,mem,key,val⟩ := source m
    obtain ⟨lo,hi,_⟩ := aligned mem
    unfold Piece.stop at hi
    have part : p.part ∈ cs.map (commonPart j.options) := by
      rw [← preserved (b.val+x.val) (cs.map (commonPart j.options)) []]
      exact List.mem_map_of_mem mem
    obtain ⟨c,live,eq⟩ := List.mem_map.mp part
    rw [← key,← eq]
    exact ⟨inside c live,by omega⟩
  obtain ⟨w,run,_⟩ := assigned v b os.slice room
  refine ⟨os,y,z,w,pack,run,?_⟩
  intro p mem
  have has : describe id b.val p ∈ os.slice.val.map (fun q => (q.1,q.2.val)) := by
    rw [pairs]
    exact List.mem_map_of_mem mem
  obtain ⟨q,m,key⟩ := List.mem_map.mp has
  have hit : q.1 = id p.part.block.id := congrArg Prod.fst key
  have agree : ∀ s ∈ os.slice.val, s.1 = id p.part.block.id → s.2.val = p.addr - b.val := by
    intro s h g
    obtain ⟨t,mt,eq,val⟩ := source h
    rw [unique id same mt mem (eq.trans g)] at val
    exact val.symm
  obtain ⟨a,lookup,val⟩ := fetched run room ⟨q,m,hit⟩ agree
  have lo := (aligned mem).1
  exact ⟨a,lookup,by omega⟩

end LinkReference.Storage
