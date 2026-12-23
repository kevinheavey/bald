import LinkReferenceDynamicRuntimeValues

/-! Two objects with the same data keep it after the loader wrote to their libraries, including any part without contents in the file. -/
namespace LinkReference.Dynamic.RuntimeCompare.Application
open Relr.Mapping Relr.Dynamic
open Relr.Dynamic.Mixed (Image)
open Relr.Dynamic.Runtime (Call)
open TlsCompare (initial)

variable {o : Image} {a n k i : Nat}

def Placed (o : Image) (cs : List Runtime.Cell) :=
  ∃ rs, Runtime.records o = .ok rs ∧
    (cs.map fun c => (c.site,c.size)).Perm (rs.map fun q => (q.offset,width o q))

theorem unchanged (h : Plain o a n k) {cs : List Runtime.Cell} (t : Placed o cs)
    (calls : List Call) (hi : i < n) :
    Runtime.loaded (initial o) cs calls (a+i) = initial o (a+i) := by
  obtain ⟨_,_,_,_,_,rs,found,stable⟩ := h
  obtain ⟨rows,decoded,perm⟩ := t
  simp [decoded,Except.toOption] at found
  subst rs
  apply Runtime.preserved
  intro c hc
  have site := List.mem_map_of_mem (f := fun c : Runtime.Cell => (c.site,c.size)) hc
  obtain ⟨q,hq,eq⟩ := List.mem_map.mp (perm.mem_iff.mp site)
  have away := stable q hq
  simp only [Prod.mk.injEq] at eq
  omega

theorem zero (h : Plain o a n k) (hi : i < n) (tail : k ≤ i) : initial o (a+i) = 0 := by
  obtain ⟨_,_,layout,_,outside,_⟩ := h
  have miss : offsetOf o.dir.ss (a+i) = none := by
    apply offsetOf_none.mpr
    intro h hh inside
    simp only [hit,decide_eq_true_eq,Nat.lt_min] at inside
    have endFile := outside h hh inside.1
    omega
  rw [initial,memory,loaded_default layout,miss]
  rfl

theorem sameBytes {l m : Image} {p q : Nat} (h : SameData l m p q n)
    {cs ds : List Runtime.Cell} (t : Placed l cs) (u : Placed m ds) (xs ys : List Call) (hi : i < n) :
    Runtime.loaded (initial l) cs xs (p+i) = Runtime.loaded (initial m) ds ys (q+i) := by
  obtain ⟨_,left,right,eq⟩ := h
  rw [unchanged left t xs hi,unchanged right u ys hi]
  by_cases pre : i < max (backing l p n) (backing m q n)
  · simpa [Relr.Store.read,pre] using congrArg (·[i]?) eq
  · exact (zero left hi (by omega)).trans (zero right hi (by omega)).symm

end LinkReference.Dynamic.RuntimeCompare.Application
