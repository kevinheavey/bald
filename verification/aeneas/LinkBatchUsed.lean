import LinkBatchActive

/-! Every initialized contribution comes from a selected object.
Recover its global row in that object's scan, independently of the
number and order of contributions it supplies. -/
open Aeneas Aeneas.Std Result LinkObjects LinkPlan LinkResolve Relr.Elf Relr.Elf.Objects
namespace LinkReference.Batch
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {r : Request} {j : Job} {p : Part} {idx : Nat} {b : ByteArray} {f : FileInfo}
    {sec : Section} {ms : List ByteArray}

theorem physical_slot (src : Origin ms p idx b f sec) :
    p.block.object.fileSlot = some (p.block.id / LinkIndex.stride) := by
  rw [origin_index src]
  obtain ⟨md,parsed,cs,q,part,rfl⟩ := src.2.2.2.2.2.2.2.1
  -- SUBALIGN changes the alignment, not the block.
  change q.block.object.fileSlot = some idx
  unfold readPart partFrom at part
  split at part
  · simp [pure,Except.pure] at part
  obtain ⟨_,_,next⟩ := bind_read part
  split at next
  · obtain ⟨_,_,bad⟩ := bind_read next
    simp [pure,Except.pure] at bad
  obtain ⟨_,_,more⟩ := bind_read next
  obtain ⟨⟨_,_⟩,_,rest⟩ := bind_read more
  obtain ⟨_,_,h⟩ := bind_read rest
  simp only [pure,Except.pure,Except.ok.injEq,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨rfl,_⟩ := h
  exact (declarations parsed).fileSlot

theorem used_row (ready : prepare r = .ok j) (mem : p ∈ j.parts) (data : p.zeroFill = false)
    {i : Nat} {x : Spelling} (hit : (inputNames r (p.block.id / LinkIndex.stride))[i]? = some x) :
    (⟨p.block.id / LinkIndex.stride,i,x⟩ : InputRow) ∈ activeRows r j := by
  obtain ⟨ms,_,plan,_,origin⟩ := prepared ready
  have live : p.block ∈ kept j.source (oracle j.source.input) := by
    rw [← plan]
    exact List.mem_map_of_mem mem
  have member := (List.mem_filter.mp (List.mem_filter.mp live).1).2
  have selected : p.block.object ∈ select j.source.input := (of_decide_eq_true member).1
  rcases origin p mem with ⟨_,_,rfl⟩ | ⟨idx,b,f,sec,src⟩
  · contradiction
  refine List.mem_flatMap.mpr ⟨_,selected,?_⟩
  rw [rowsOf,physical_slot src]
  exact indexed_row.mpr hit

theorem used (ready : prepare r = .ok j) {x : Spelling} (mem : x ∈ inputs r j) :
    ∃ row ∈ activeRows r j, row.spelling = x := by
  obtain ⟨p,part,hit⟩ := List.mem_flatMap.mp mem
  obtain ⟨inParts,data⟩ := List.mem_filter.mp part
  obtain ⟨i,slot⟩ := List.mem_iff_getElem?.mp hit
  exact ⟨_,used_row ready inParts (by simpa using data) slot,rfl⟩

end LinkReference.Batch
