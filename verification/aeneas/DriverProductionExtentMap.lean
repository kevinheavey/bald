import DriverFreshZeros

/-! Fresh, unsplit output only. The boundary starts after settle, so replacement
means current = 0, prepared = none. The file and any retained map refer to
the same private working inode. Successful extension reads as zero, remapping
preserves the file, and truncation preserves shared writes below EOF.
Helpers touch only zeros and finish before a conflicting access. -/
namespace DriverProductionExtent
open LinkRoutes DriverFreshZeros

/-- Outcomes of individual external operations. A failed remap drops the old
map and retries with a whole-file mmap. During concurrent shrink that mmap
may observe either length. -/
structure File where
  current : Nat
  prepared : Option Nat
  early : List Nat
  touches : List Nat
  embedded : Bool
  losesWrites : Bool
  cloneOK : Bool
  setLenOK : Bool
  finishOK : Bool
  joinOK : Bool
  remapped : Bool
  mmapLength : Option Nat

namespace File

def background (f : File) (n : Nat) : Bool :=
  !f.embedded && decide (n < f.current) && !f.losesWrites

def backing (f : File) (n : Nat) := if f.background n then f.current else n

def capacity (f : File) (n : Nat) : Option Nat :=
  match f.prepared with
  | some m => if n ≤ m then some m else if f.remapped then some n else f.mmapLength
  | none => f.mmapLength

/-- Fresh allocation, metadata, required reservations, page preparation and
map finish are external. In particular, there is no split debug overlay.
Only demand a successful mmap when a prepared map cannot be used. -/
structure Conditions (f : File) (n : Nat) : Prop where
  sized : f.setLenOK = true
  finish : f.finishOK = true
  worker : f.background n = true → f.cloneOK = true ∧ f.joinOK = true
  early : ∀ i ∈ f.early, i < f.current
  touches : ∀ i ∈ f.touches, i < n
  mmap : (f.prepared = none ∨ ∃ m, f.prepared = some m ∧ m < n ∧ f.remapped = false) →
    f.mmapLength = some n ∨ (f.background n = true ∧ f.mmapLength = some f.current)

/-- Expose only the requested prefix, even for a covering oversized map.
The early touches precede resizing, later touches stay below the new EOF. -/
def prepare (f : File) (base n : Nat) : Option ByteArray := do
  let old ← mapped f.current f.current f.early
  guard (f.setLenOK && (!f.background n || f.cloneOK))
  let m ← f.capacity n
  guard (base ≤ n ∧ n ≤ m)
  guard (f.touches.all (· < n))
  return touch (resize old (f.backing n)) f.touches

def initial (f : File) (base n : Nat) :=
  (f.prepare base n).map fun b => b.extract 0 n

/-- The shrink worker cuts the backing file after the first part of the
trace. For synchronous sizing the cut is redundant. A failed map finish
or join prevents delivery of the image. -/
def complete (f : File) (base n : Nat) (before after : Stores) : Option ByteArray := do
  let b ← f.prepare base n
  let out := write ((write b before).extract 0 n) after
  guard (f.finishOK && (!f.background n || f.joinOK))
  return out

theorem backing_ge (f : File) (n : Nat) : n ≤ f.backing n := by
  unfold backing
  split
  · rename_i h
    simp [background] at h
    omega
  · exact Nat.le_refl _

theorem covers {f : File} {n} (h : Conditions f n) :
    ∃ m, f.capacity n = some m ∧ n ≤ m := by
  have fallback (need : f.prepared = none ∨ ∃ m, f.prepared = some m ∧ m < n ∧ f.remapped = false) :
      ∃ m, f.mmapLength = some m ∧ n ≤ m := by
    rcases h.mmap need with e | ⟨bg,e⟩
    · exact ⟨_,e,Nat.le_refl _⟩
    · exact ⟨_,e,by simpa [backing,bg] using f.backing_ge n⟩
  unfold capacity
  cases e : f.prepared with
  | none => exact fallback (.inl e)
  | some m =>
    by_cases le : n ≤ m
    · exact ⟨m,by simp [le],le⟩
    cases r : f.remapped with
    | true => exact ⟨n,by simp [le],Nat.le_refl _⟩
    | false => simpa [le,r] using fallback (.inr ⟨m,e,by omega,r⟩)

private theorem resize_zero (k n : Nat) :
    resize (zeros k) n = resize ByteArray.empty n := by
  apply ByteArray.ext
  apply Array.ext
  · simp [resize]
  · intro i lo hi
    simp [resize,zeros]
    by_cases h : i < k
    · rw [Array.getElem?_eq_getElem (by simpa using h)]
      simp
    · rw [Array.getElem?_eq_none (by simp; omega)]
      rfl

theorem fresh {f : File} {base n} (h : Conditions f n) (splitAt : base ≤ n) :
    f.initial base n = some (zeros n) := by
  obtain ⟨m,cap,le⟩ := covers h
  have copy : (!f.background n || f.cloneOK) = true := by
    cases e : f.background n
    · rfl
    · simp [(h.worker e).1]
  have safe := List.all_eq_true.mpr (fun i mem => decide_eq_true (h.touches i mem))
  have old := mapped_eq (Nat.le_refl _) h.early
  have late := mapped_eq (f.backing_ge n) (fun i mem => Nat.lt_of_lt_of_le (h.touches i mem) (f.backing_ge n))
  rw [mapped,ite_eq_left ⟨f.backing_ge n,List.all_eq_true.mpr fun i mem =>
    decide_eq_true (Nat.lt_of_lt_of_le (h.touches i mem) (f.backing_ge n))⟩] at late
  simpa [initial,prepare,old,h.sized,copy,cap,splitAt,le,safe,resize_zero,guard] using late

end File

/-- Shrink may occur between any two stores. Projecting to the retained
prefix commutes with a store, including a repeated or out-of-bounds store. -/
theorem truncate (b : ByteArray) (n : Nat) (ws : Stores) :
    (write b ws).extract 0 n = write (b.extract 0 n) ws := by
  induction ws generalizing b with
  | nil => rfl
  | cons x xs ih =>
    change (write (store b x) xs).extract _ _ = write (store _ x) xs
    rw [ih]
    congr 1
    apply ByteArray.ext
    apply Array.ext_getElem?
    intro i
    simp [store,Array.getElem?_extract,Array.getElem?_setIfInBounds]
    by_cases eq : x.1 = i
    · by_cases sm : i < min n b.size
      · simp [eq,sm,(Nat.lt_min.mp sm).2]
      · simp [eq,sm]
    · simp [eq]

theorem File.completed {f : File} {base n} (h : f.Conditions n) (splitAt : base ≤ n)
    (before after : Stores) :
    f.complete base n before after = some (write (zeros n) (before ++ after)) := by
  have m := File.fresh h splitAt
  have joined : (!f.background n || f.joinOK) = true := by
    cases e : f.background n
    · rfl
    · simp [(h.worker e).2]
  obtain ⟨b,hb,hz⟩ := Option.map_eq_some_iff.mp m
  change b.extract 0 n = _ at hz
  simp [File.complete,hb,h.finish,joined,guard,truncate,hz]
  simp [write,List.foldl_append]

/-- Only the content slice is passed to ImageEdits.apply. Later edits
can overwrite earlier stores. This bound says nothing about their values. -/
theorem edits {base : Nat} {ws : Stores} (b : ByteArray)
    (inside : ∀ x ∈ ws, x.1 < base) :
    (write b ws).size = b.size ∧ (write b ws).extract base b.size = b.extract base b.size := by
  induction ws generalizing b with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨size,same⟩ := ih (store b x) (fun y m => inside y (List.mem_cons_of_mem _ m))
    have len : (store b x).size = b.size := Array.size_setIfInBounds
    rw [len] at same
    refine ⟨size.trans len,same.trans ?_⟩
    apply ByteArray.ext
    apply Array.ext_getElem?
    intro j
    simp only [ByteArray.data_extract,Array.getElem?_extract,store,Array.size_setIfInBounds]
    split
    · have := inside x List.mem_cons_self
      exact Array.getElem?_setIfInBounds_ne (by omega)
    · rfl

#print axioms File.covers
#print axioms File.fresh
#print axioms truncate
#print axioms File.completed
#print axioms edits
end DriverProductionExtent
