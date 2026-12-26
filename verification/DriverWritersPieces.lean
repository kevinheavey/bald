import DriverWritersStores
import CoreLinkPatch

/-! Expand the byte pieces of CoreLink.Patch.puts (in particular the result
of Apply.Stores.puts) into the actual list model used by LinkRoutes.
The order of pieces matters. A relocation can overwrite copied bytes. -/
namespace DriverWriters
open LinkRoutes CoreLink

def emit (start : Nat) : List UInt8 → Stores
  | [] => []
  | b :: bs => (start,b) :: emit (start+1) bs

abbrev Pieces := List (Nat × ByteArray)

def stores (ps : Pieces) : Stores := ps.flatMap fun (start,b) => emit start b.data.toList

theorem emit_range {start : Nat} {bs : List UInt8} {x} (mem : x ∈ emit start bs) :
    start ≤ x.1 ∧ x.1 < start + bs.length := by
  induction bs generalizing start with
  | nil => simp [emit] at mem
  | cons b bs ih =>
    rw [List.length_cons]
    rcases List.mem_cons.mp mem with rfl | m
    · simp
    · have := ih m; omega

theorem range {ps : Pieces} {x} (mem : x ∈ stores ps) :
    ∃ q ∈ ps, q.1 ≤ x.1 ∧ x.1 < q.1 + q.2.size := by
  obtain ⟨⟨p,b⟩,m,h⟩ := List.mem_flatMap.mp mem
  exact ⟨(p,b),m,by simpa only [Array.length_toList,ByteArray.size] using emit_range h⟩

private theorem emitted (b : ByteArray) (p i : Nat) (bs : List UInt8) (fits : p + bs.length ≤ b.data.size) :
    (write b (emit p bs)).data[i]? =
      if p ≤ i ∧ i < p + bs.length then bs[i-p]? else b.data[i]? := by
  induction bs generalizing b p with
  | nil => simp [emit,write]; omega
  | cons x xs ih =>
    rw [List.length_cons] at fits
    change (write (store b (p,x)) (emit (p+1) xs)).data[i]? = _
    rw [ih _ _ (by simp only [store,Array.size_setIfInBounds]; omega),List.length_cons]
    simp only [store,Array.getElem?_setIfInBounds]
    by_cases eq : p = i
    · subst i
      rw [ite_eq_right (by omega),ite_eq_left rfl,ite_eq_left (by omega),ite_eq_left (by omega),Nat.sub_self]; rfl
    by_cases inside : p ≤ i ∧ i < p + (xs.length + 1)
    · rw [ite_eq_left (by omega),ite_eq_left inside,show i-p = i-(p+1)+1 by omega,List.getElem?_cons_succ]
    · rw [ite_eq_right (by omega),ite_eq_right inside,ite_eq_right eq]

theorem put {b c data : ByteArray} {p : Nat} (ok : Patch.put b p data = .ok c) :
    write b (emit p data.data.toList) = c := by
  obtain ⟨len,fit,at_,out⟩ := Patch.put_exact ok
  apply ByteArray.ext
  apply Array.ext_getElem?
  intro i
  rw [emitted _ _ _ _ (by simpa only [Array.length_toList,ByteArray.size] using fit),Array.length_toList]
  change (if p ≤ i ∧ i < p + data.size then _ else _) = _
  split
  · rename_i h
    rw [Array.getElem?_toList]
    have size : c.data.size = b.size := len
    have eq := congrArg (fun a : ByteArray => a.data[i-p]?) at_
    simp only [ByteArray.data_extract,Array.getElem?_extract] at eq
    rw [ite_eq_left (by omega),show p+(i-p) = i by omega] at eq
    exact eq.symm
  · exact (out i (by omega)).symm

theorem puts {b c : ByteArray} {ps : Pieces} (ok : Patch.puts b ps = .ok c) :
    write b (stores ps) = c ∧ ∀ x ∈ stores ps, x.1 < b.size := by
  induction ps generalizing b with
  | nil => cases ok; exact ⟨rfl,by simp [stores]⟩
  | cons q qs ih =>
    simp only [Patch.puts,List.foldlM_cons,bind_ok] at ok
    obtain ⟨d,one,rest⟩ := ok
    obtain ⟨eq,bounds⟩ := ih rest
    obtain ⟨size,fit,_⟩ := Patch.put_exact one
    change write b (emit q.1 q.2.data.toList ++ stores qs) = c ∧ _
    refine ⟨by rw [write_append,put one,eq],?_⟩
    intro x mem
    change x ∈ emit q.1 q.2.data.toList ++ stores qs at mem
    rcases List.mem_append.mp mem with m | m
    · have := emit_range m
      rw [Array.length_toList] at this
      exact Nat.lt_of_lt_of_le this.2 fit
    · rw [← size]; exact bounds x m

#print axioms puts
end DriverWriters
