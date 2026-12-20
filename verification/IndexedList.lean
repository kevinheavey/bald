import Std

/-! ELF readers keep the index first, matching (slot, record) pairs in
the relocation and symbol tables. Use the standard zipIdx operation
and reverse the components at this boundary. -/
namespace List
variable {α : Type u}

def indexedFrom (i : Nat) (xs : List α) := (xs.zipIdx i).map Prod.swap
def indexed (xs : List α) := xs.indexedFrom 0

theorem indexedFrom_map_fst (i : Nat) (xs : List α) :
    (xs.indexedFrom i).map Prod.fst = range' i xs.length := by
  rw [indexedFrom,map_map]
  exact zipIdx_map_snd i xs

theorem indexedFrom_map_snd (i : Nat) (xs : List α) :
    (xs.indexedFrom i).map Prod.snd = xs := by
  rw [indexedFrom,map_map]
  exact zipIdx_map_fst i xs

@[simp] theorem indexed_map_fst (xs : List α) :
    xs.indexed.map Prod.fst = range xs.length := by
  rw [indexed,indexedFrom_map_fst,range_eq_range']

@[simp] theorem indexed_map_snd (xs : List α) :
    xs.indexed.map Prod.snd = xs := indexedFrom_map_snd ..

theorem indexedFrom_eq_zip_range' {xs : List α} {i : Nat} :
    xs.indexedFrom i = (range' i xs.length).zip xs :=
  zip_of_prod (indexedFrom_map_fst ..) (indexedFrom_map_snd ..)

theorem indexed_eq_zip_range {xs : List α} : xs.indexed = (range xs.length).zip xs :=
  zip_of_prod (indexed_map_fst _) (indexed_map_snd _)

@[simp] theorem indexed_length {xs : List α} : xs.indexed.length = xs.length := by
  simp [indexed,indexedFrom]

theorem getElem_indexed {xs : List α} {i : Nat} {h : i < xs.indexed.length} :
    xs.indexed[i] = (i, xs[i]'(by simpa using h)) := by
  simp [indexed,indexedFrom,getElem_zipIdx]

theorem getElem?_indexedFrom {xs : List α} {i j : Nat} :
    (xs.indexedFrom i)[j]? = xs[j]?.map fun a => (i+j,a) := by
  simp [indexedFrom,getElem?_zipIdx,Function.comp_def]

private theorem swap_mem {xs : List α} {i n : Nat} {a : α}
    (h : (i,a) ∈ xs.indexedFrom n) : (a,i) ∈ xs.zipIdx n := by
  obtain ⟨⟨x,j⟩,m,e⟩ := mem_map.mp h
  change (j,x) = (i,a) at e
  cases e
  exact m

theorem mem_indexedFrom {xs : List α} {i n : Nat} {a : α}
    (h : (i,a) ∈ xs.indexedFrom n) :
    n ≤ i ∧ i < n + xs.length ∧ a = xs[i-n]'(by
      have m := mem_zipIdx (swap_mem h)
      omega) := mem_zipIdx (swap_mem h)

theorem mem_indexed {xs : List α} {i : Nat} {a : α} (h : (i,a) ∈ xs.indexed) :
    i < xs.length ∧ a = xs[i]'(mem_zipIdx' (swap_mem h)).1 :=
  mem_zipIdx' (swap_mem h)

theorem snd_mem_of_mem_indexed {xs : List α} {p : Nat × α} (h : p ∈ xs.indexed) :
    p.2 ∈ xs := by
  simpa using List.mem_map_of_mem (f := Prod.snd) h

theorem mk_mem_indexed_iff_getElem? {xs : List α} {i : Nat} {a : α} :
    (i,a) ∈ xs.indexed ↔ xs[i]? = some a := by
  rw [← mk_mem_zipIdx_iff_getElem?]
  exact ⟨swap_mem, fun h => mem_map.mpr ⟨(a,i),h,rfl⟩⟩

theorem mem_indexed_iff_getElem? {xs : List α} {p : Nat × α} :
    p ∈ xs.indexed ↔ xs[p.1]? = some p.2 := mk_mem_indexed_iff_getElem?

end List
