import LinkBatchSymbols

/-! Global IDs may have holes within one file, appear out of order,
or exceed the file's symbol count. A global that occurs in this
file uses its first occurrence as the normalized defining row.
A global used only by another file is never queried here. -/
open Aeneas Aeneas.Std Relr.Extracted.Reader
namespace LinkReference.Batch
set_option maxHeartbeats 3000000

structure Numbering (s : Symbols) (ids : List Std.U32) (total : Nat) : Prop where
  length : s.firstGlobal.val + ids.length = s.rows.length
  symbols : s.rows.length ≤ 2^32
  space : total ≤ Std.Usize.max
  bound : ∀ id ∈ ids, id.val < total
  shared : ∀ (i j : Nat) id, ids[i]? = some id → ids[j]? = some id →
    s.rows[s.firstGlobal.val + i]? = s.rows[s.firstGlobal.val + j]?

namespace Numbering

variable {s : Symbols} {ids : List Std.U32} {total : Nat}

def idFor (s : Symbols) (ids : List Std.U32) (n : Std.U32) :=
  ids[n.val - s.firstGlobal.val]?.getD 0#u32

def representativeAt (s : Symbols) (ids : List Std.U32) (id : Std.U32) : Std.U32 :=
  scalar (s.firstGlobal.val + ids.idxOf id)

def directory (h : Numbering s ids total) : Slice Std.U32 :=
  .from ((List.range total).map fun i => representativeAt s ids (scalar i))
    (by simpa using h.space)

theorem scalar_val {i : Nat} (fit : i < 2^32) : (scalar i : Std.U32).val = i :=
  (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt fit)

theorem ownership (h : Numbering s ids total) {i : Nat} {id : Std.U32} (hit : ids[i]? = some id) :
    h.directory.val[id.val]? = some (representativeAt s ids id) ∧
    s.rows[(representativeAt s ids id).val]? = s.rows[s.firstGlobal.val + i]? := by
  have mem := List.mem_iff_getElem?.mpr ⟨i,hit⟩
  have lt := List.idxOf_lt_length_of_mem mem
  have first : ids[ids.idxOf id]? = some id := by
    rw [List.getElem?_eq_getElem lt,List.getElem_idxOf lt]
  have small : s.firstGlobal.val + ids.idxOf id < 2^32 := by
    have := h.length
    have := h.symbols
    omega
  refine ⟨?_,?_⟩
  · simp [directory,h.bound _ mem,scalar_id]
  · rw [representativeAt,scalar_val small,h.shared _ _ _ first hit]

def relabel (h : Numbering s ids total) : Symbols :=
  { s with
    redirect := idFor s ids
    owners := h.directory
    preserves := by
      intro n o read gl
      let off := n.val - s.firstGlobal.val
      have inside : off < ids.length := by
        have := h.length
        have := (List.getElem?_eq_some_iff.mp read).1
        unfold off
        omega
      have found := List.getElem?_eq_getElem inside
      have id : idFor s ids n = ids[off] := by simp [idFor,off,inside]
      obtain ⟨owner,chosen⟩ := h.ownership found
      rw [show s.firstGlobal.val + off = n.val from Nat.add_sub_of_le gl,read] at chosen
      rw [id]
      exact ⟨_,owner,chosen⟩ }

theorem same (h : Numbering s ids total) : SameRows h.relabel s := ⟨rfl,rfl⟩

theorem capacity (h : Numbering s ids total) : h.relabel.owners.val.length = total := by
  change h.directory.val.length = total
  simp [directory]

theorem row (h : Numbering s ids total) : h.relabel.row.val = ids := by
  have len := h.length
  have size : h.relabel.row.val.length = ids.length := by
    simp only [Symbols.row,Symbols.ids,Slice.from_val,List.length_map,List.length_drop,List.length_range,
      h.same.rows,h.same.boundary]
    omega
  apply List.ext_getElem?
  intro i
  by_cases lt : i < ids.length
  · let n := scalar (s.firstGlobal.val + i) (ty := .U32)
    have value : n.val = s.firstGlobal.val + i := scalar_val (by have := h.symbols; omega)
    have gl : h.relabel.firstGlobal.val ≤ n.val := by rw [h.same.boundary,value]; omega
    have inside : n.val < h.relabel.rows.length := by rw [h.same.rows]; omega
    have atId := Symbols.globalId (n := n) (List.getElem?_eq_getElem inside) gl
    rw [h.same.boundary,value,Nat.add_sub_cancel_left] at atId
    rw [atId]
    change some (idFor s ids n) = _
    simp [idFor,value,lt]
  · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

end Numbering
end LinkReference.Batch
