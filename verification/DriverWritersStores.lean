import LinkRoutes

/-! Recover individual store offsets from frame conditions. A fixed list of stores
cannot restore an arbitrary initial byte after overwriting it. Checking only a
zero-filled output would miss even a single store of zero. -/
namespace DriverWriters
open LinkRoutes

def fill (n : Nat) (v : UInt8) : ByteArray := ⟨Array.replicate n v⟩

def Preserves (n : Nat) (ws : Stores) (zone : Nat → Prop) : Prop :=
  ∀ v i, ¬zone i → (write (fill n v) ws).data[i]? = (fill n v).data[i]?

private theorem agrees {a b : ByteArray} (size : a.data.size = b.data.size)
    (ws : Stores) (i : Nat) (hit : a.data[i]? = b.data[i]? ∨ ∃ v, (i,v) ∈ ws) :
    (write a ws).data[i]? = (write b ws).data[i]? := by
  induction ws generalizing a b with
  | nil => simpa [write] using hit
  | cons x xs ih =>
    apply ih (a := store a x) (b := store b x) (by simp [store,size])
    by_cases h : x.1 = i
    · exact .inl (by simp [store,Array.getElem?_setIfInBounds,h,size])
    rcases hit with e | ⟨v,mem⟩
    · exact .inl (by simp [store,h,e])
    rcases List.mem_cons.mp mem with rfl | m
    · exact False.elim (h rfl)
    · exact .inr ⟨v,m⟩

theorem Preserves.store {n ws zone} (h : Preserves n ws zone) {x : Nat × UInt8}
    (mem : x ∈ ws) (lt : x.1 < n) : zone x.1 := by
  apply Classical.byContradiction
  intro outside
  have eq := agrees (a := fill n 0) (b := fill n 1) (by simp [fill]) ws x.1 (.inr ⟨x.2,mem⟩)
  rw [h 0 _ outside,h 1 _ outside] at eq
  simp [fill,lt] at eq

theorem preserves_of_mem {ws : Stores} {n z} (all : ∀ x ∈ ws, z x.1) : Preserves n ws z := by
  intro v i h
  suffices ∀ b, (write b ws).data[i]? = b.data[i]? from this _
  intro b
  induction ws generalizing b with
  | nil => rfl
  | cons x xs ih =>
    have ne : x.1 ≠ i := fun e => h (e ▸ all x List.mem_cons_self)
    exact (ih (fun y m => all y (List.mem_cons_of_mem _ m)) (store b x)).trans (by simp [store,ne])

/-- Intersect a stage's frame condition with the slice actually passed to
the writer. A generic permission to write in the tail is too broad. -/
theorem Preserves.limit {n ws zone} (h : Preserves n ws zone) {stop : Nat} {target : Nat → Prop}
    (bound : ∀ x ∈ ws, x.1 < stop) (le : stop ≤ n)
    (inside : ∀ i, i < stop → zone i → target i) : Preserves n ws target :=
  preserves_of_mem fun x m => inside _ (bound x m) (h.store m (Nat.lt_of_lt_of_le (bound x m) le))

/-- Some stages require zeros in their own region. Probe only one byte
outside it, so both inputs still meet that precondition. -/
theorem preserves_fresh {n stop : Nat} {ws : Stores} {zone target : Nat → Prop}
    (fits : ∀ x ∈ ws, x.1 < stop) (le : stop ≤ n)
    (inside : ∀ i, zone i → i < stop → target i)
    (room : ∀ i, zone i → i < n)
    (same : ∀ b : ByteArray, b.size = n → (∀ i, zone i → b.data[i]? = some 0) →
      ∀ i, ¬zone i → i < stop → (write b ws).data[i]? = b.data[i]?) :
    Preserves n ws target := by
  apply preserves_of_mem
  intro x mem
  have lt := fits x mem
  have size : (zeros n).size = n := Array.size_replicate
  have hit : x.1 < (zeros n).data.size := Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_le lt le) size.symm
  have fresh : ∀ i, zone i → (zeros n).data[i]? = some 0 := by
    intro i hi
    simp [zeros,room i hi]
  apply inside _ _ lt
  apply Classical.byContradiction
  intro outside
  let probe := store (zeros n) (x.1,1)
  have len : probe.size = n := by simp only [probe,store,ByteArray.size,Array.size_setIfInBounds]; exact size
  have clear : ∀ i, zone i → probe.data[i]? = some 0 := by
    intro i hi
    have ne : x.1 ≠ i := fun eq => outside (eq.symm ▸ hi)
    exact (Array.getElem?_setIfInBounds_ne ne).trans (fresh i hi)
  have eq := agrees (a := zeros n) (b := probe) (size.trans len.symm) ws x.1 (.inr ⟨x.2,mem⟩)
  rw [same _ size fresh _ outside lt,same _ len clear _ outside lt] at eq
  have at_ : probe.data[x.1]? = some 1 := Array.getElem?_setIfInBounds_self_of_lt hit
  rw [at_] at eq
  have := Nat.lt_of_lt_of_le lt le
  simp [zeros,this] at eq

#print axioms Preserves.store
#print axioms preserves_fresh
end DriverWriters
