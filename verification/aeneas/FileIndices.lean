import RangeSteps
import ParLaws

/-! Indexed scans walk exactly the input sections of one file. -/
open Aeneas Aeneas.Std Result core.iter.traits.iterator

namespace FileIndices
variable {α β : Type}

def index (n : Nat) : Std.Usize := ⟨BitVec.ofNat _ n⟩

theorem val (n : Nat) (room : n ≤ Std.Usize.max) : (index n).val = n := by
  show (BitVec.ofNat _ n).toNat = n
  rw [BitVec.toNat_ofNat]
  refine Nat.mod_eq_of_lt ?_
  scalar_tac

def indices (s : Slice α) := s.val.zipIdx.map fun e => index e.2

private theorem walk (hi : Std.Usize) : ∀ (xs : List α) (lo : Std.Usize), lo.val + xs.length = hi.val →
    (IteratorRange core.iter.range.StepUsize).Yields ⟨lo,hi⟩ ((xs.zipIdx lo.val).map fun e => index e.2) := by
  intro xs
  induction xs with
  | nil =>
    intro lo bound
    exact .nil (RangeSteps.stop lo hi (by simp at bound; omega))
  | cons p rest ih =>
    intro lo bound
    simp only [List.length_cons] at bound
    obtain ⟨j,same,step⟩ := RangeSteps.advance lo hi (by omega)
    rw [List.zipIdx_cons,List.map_cons]
    have first : index lo.val = lo := UScalar.eq_of_val_eq (val lo.val (by scalar_tac))
    simp only [first,← same]
    exact .cons step (ih j (by omega))

theorem all (s : Slice α) :
    (IteratorRange core.iter.range.StepUsize).Yields ⟨0#usize,Slice.len s⟩ (indices s) :=
  walk (Slice.len s) s.val 0#usize (by simp)

theorem read (s : Slice α) {p : α} {n : Nat} (numbered : (p,n) ∈ s.val.zipIdx) :
    Slice.index_usize s (index n) = ok p ∧ (index n).val = n ∧ n < s.val.length := by
  obtain ⟨_,inside,same⟩ := List.mem_zipIdx numbered
  simp at inside same
  have number := val n (by have := s.property; omega)
  refine ⟨?_,number,inside⟩
  rw [same]
  simp [Slice.index_usize,Slice.getElem?_Usize_eq,number,List.getElem?_eq_getElem inside]

theorem pick (s : Slice α) (d : α) (i : Std.Usize) (mem : i ∈ indices s) :
    Slice.index_usize s i = ok (s.val[i.val]?.getD d) ∧ i.val < s.val.length := by
  obtain ⟨⟨p,n⟩,num,rfl⟩ := List.mem_map.mp mem
  obtain ⟨hit,same,inside⟩ := read s num
  refine ⟨?_,by rw [same]; exact inside⟩
  rw [hit]
  have eq := (List.mem_zipIdx num).2.2
  simp at eq
  simp [same,List.getElem?_eq_getElem inside,eq]

/-- Selection by index gives exactly the rows selected by their contents. -/
theorem selected (s : Slice α) (d : α) (keep : α → Bool) (emit : Nat → α → β) :
    let row := fun i : Std.Usize => s.val[i.val]?.getD d
    ((indices s).filter fun i => keep (row i)).map (fun i => emit i.val (row i)) =
      (s.val.zipIdx.filter fun p => keep p.1).map (fun p => emit p.2 p.1) := by
  intro row
  have hit {p : α} {n : Nat} (mem : (p,n) ∈ s.val.zipIdx) : row (index n) = p := by
    obtain ⟨_,v,inside⟩ := read s mem
    have same := (List.mem_zipIdx mem).2.2
    simpa [row,v,List.getElem?_eq_getElem inside] using same.symm
  rw [indices,List.filter_map,List.map_map]
  have same : (s.val.zipIdx.filter fun p => keep (row (index p.2))) = s.val.zipIdx.filter fun p => keep p.1 :=
    List.filter_congr fun ⟨_,_⟩ mem => congrArg keep (hit mem)
  simp only [Function.comp_def,same]
  exact List.map_congr_left fun ⟨p,n⟩ mem => by
    have before := (List.mem_filter.mp mem).1
    simp only [hit before,(read s before).2.1]

end FileIndices
