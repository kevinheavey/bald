import LinkResolveContract

/-! Coalesce selected tentative definitions, preserving the maximum
size and the maximum alignment independently. A common declaration
participates in extraction before this step. -/
namespace LinkResolve

variable {ds : List Defn} {c : Common}

def Superseded (ds : List Defn) (k : Nat) :=
  ∃ d ∈ ds, d.common = none ∧ d.weak = false ∧ d.key = k

theorem allocation_iff :
    c ∈ allocations ds ↔
    (∃ d ∈ ds, d.key = c.key ∧ d.common = some c.name) ∧
    ¬Superseded ds c.key ∧ c = aggregate ds c.key c.name := by
  have test (k : Nat) :
      (!(ordinaryDefs ds).any (fun d => !d.weak && d.key == k)) = true ↔ ¬Superseded ds k := by
    rw [Bool.not_eq_true',← Bool.not_eq_true]
    simp [ordinaryDefs,Superseded]
  constructor
  · intro m
    obtain ⟨⟨k,name⟩,mem,rfl⟩ := List.mem_map.mp m
    obtain ⟨keys,needed⟩ := List.mem_filter.mp mem
    obtain ⟨d,row,h⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp keys)
    obtain ⟨n,yes,eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    exact ⟨⟨d,row,rfl,yes⟩,(test _).mp needed,rfl⟩
  · rintro ⟨⟨d,row,key,yes⟩,needed,eq⟩
    refine List.mem_map.mpr ⟨(c.key,c.name),List.mem_filter.mpr ⟨?_,(test _).mpr needed⟩,eq.symm⟩
    exact List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨d,row,by simp [yes,key]⟩)

theorem requests_iff {k : Nat} {d : Defn} :
    d ∈ requests ds k ↔ d ∈ ds ∧ d.common ≠ none ∧ d.key = k := by
  cases h : d.common <;> simp [requests,h]

/-- Any ordinary request forces the merged allocation into the small
data area, irrespective of order or which request supplies either maximum. -/
theorem large_iff (m : c ∈ allocations ds) :
    c.large ↔ ∀ d ∈ requests ds c.key,
      d.sectionId % LinkIndex.stride = LinkIndex.inputLargeCommon := by
  obtain ⟨_,_,eq⟩ := allocation_iff.mp m
  rw [eq]
  simp [aggregate]

private theorem upper (xs : List Nat) (a : Nat) :
    (xs.foldl max a ∈ xs ∨ xs.foldl max a = a) ∧ a ≤ xs.foldl max a ∧
    ∀ n ∈ xs, n ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨source,acc,high⟩ := ih (max a x)
    rw [List.foldl_cons]
    refine ⟨?_,by omega, List.forall_mem_cons.mpr ⟨by omega,high⟩⟩
    rcases source with m | h
    · exact .inl (List.mem_cons_of_mem _ m)
    by_cases bigger : a ≤ x
    · exact .inl (List.mem_cons.mpr (.inl (by omega)))
    exact .inr (by omega)

def Greatest (ds : List Defn) (f : Defn → Nat) (v : Nat) :=
  (∃ d ∈ ds, f d = v) ∧ ∀ d ∈ ds, f d ≤ v

theorem greatest (nonempty : ds ≠ []) (f : Defn → Nat) :
    Greatest ds f ((ds.map f).foldl max 0) := by
  obtain ⟨source,_,high⟩ := upper (ds.map f) 0
  refine ⟨?_,fun _ m => high _ (List.mem_map_of_mem m)⟩
  rcases source with yes | zero
  · exact List.mem_map.mp yes
  obtain ⟨d,m⟩ := List.exists_mem_of_ne_nil _ nonempty
  have := high _ (List.mem_map_of_mem m)
  exact ⟨d,m,by omega⟩

theorem maxima (mem : c ∈ allocations ds) :
    Greatest (requests ds c.key) Defn.size c.size ∧
    Greatest (requests ds c.key) Defn.value c.alignment := by
  obtain ⟨⟨d,m,key,yes⟩,_,eq⟩ := allocation_iff.mp mem
  have nonempty := List.ne_nil_of_mem (requests_iff.mpr ⟨m,by simp [yes],key⟩)
  exact ⟨(congrArg Common.size eq).symm ▸ greatest nonempty Defn.size,
    (congrArg Common.alignment eq).symm ▸ greatest nonempty Defn.value⟩

theorem normalize_ordinary (regular : ∀ d ∈ ds, d.common = none) : normalizeDefs ds = ds := by
  have keep : ordinaryDefs ds = ds := List.filter_eq_self.mpr fun d m => by simp [regular d m]
  have no : (ds.filterMap fun d => d.common.map (d.key, ·)) = [] := by
    simpa [List.filterMap_eq_nil_iff] using regular
  simp [normalizeDefs,keep,allocations,no]

end LinkResolve
