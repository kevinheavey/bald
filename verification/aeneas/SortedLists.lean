import ScatterSlots

/-! Lists that are cut into buckets, sorted bucket by bucket and joined again. -/
open bald_bucket_sort
namespace SortedLists
variable {T : Type}

theorem perm_of_some {xs ys : List T} (h : (xs.map some).Perm (ys.map some)) : xs.Perm ys := by
  simpa [List.filterMap_map] using h.filterMap id

theorem map_get (xs : List T) : (List.range xs.length).map (fun k => xs[k]?) = xs.map some :=
  List.ext_getElem (by simp) fun i h _ => by simp at h; simp [h]

/-- Each item is at the slot that a stable sort by bucket gives it. -/
def Placed (g : T → Nat) (items v : List T) : Prop :=
  v.length = items.length ∧ ∀ k < items.length, v[slot (items.map g) k]? = items[k]?

variable {g : T → Nat} {items v : List T}

theorem onto {xs : List Nat} {s : Nat} (h : s < xs.length) : ∃ k < xs.length, slot xs k = s := by
  have := (slots_perm xs).mem_iff (a := s) |>.mpr (List.mem_range.mpr h)
  simpa using this

theorem inside {xs : List Nat} {k : Nat} (h : k < xs.length) : slot xs k < xs.length := by
  have := (slots_perm xs).mem_iff (a := slot xs k) |>.mp (List.mem_map.mpr ⟨k,List.mem_range.mpr h,rfl⟩)
  simpa using this

theorem single {xs : List Nat} {k l : Nat} (hk : k < xs.length) (hl : l < xs.length) (h : slot xs k = slot xs l) : k = l := by
  rcases Nat.lt_trichotomy (xs.getD k 0) (xs.getD l 0) with a | a | a
  · have := slot_order xs hk hl (.inl a); omega
  · rcases Nat.lt_trichotomy k l with b | b | b
    · have := slot_order xs hk hl (.inr ⟨a,b⟩); omega
    · exact b
    · have := slot_order xs hl hk (.inr ⟨a.symm,b⟩); omega
  · have := slot_order xs hl hk (.inl a); omega

/-- There is such an arrangement. -/
theorem placeable (g : T → Nat) (items : List T) : ∃ v, Placed g items v := by
  classical
  have at_ (s : Fin items.length) : ∃ k, ∃ _ : k < items.length, slot (items.map g) k = s := by
    obtain ⟨k,h,e⟩ := onto (xs := items.map g) (s := s) (by simp)
    exact ⟨k,by simpa using h,e⟩
  refine ⟨List.ofFn fun s => items[(at_ s).choose]'(at_ s).choose_spec.1,by simp,fun k h => ?_⟩
  have within : slot (items.map g) k < items.length := by simpa using inside (xs := items.map g) (k := k) (by simpa using h)
  have same : (at_ ⟨_,within⟩).choose = k :=
    single (by simpa using (at_ ⟨_,within⟩).choose_spec.1) (by simpa using h) (at_ ⟨_,within⟩).choose_spec.2
  rw [List.getElem?_ofFn,dite_eq_left within,List.getElem?_eq_getElem h]
  simp only [same]

theorem Placed.perm (h : Placed g items v) : v.Perm items := by
  apply perm_of_some
  rw [← map_get v,← map_get items,h.1]
  have moved : (List.range items.length).map (fun k => items[k]?) = ((List.range items.length).map (slot (items.map g))).map (fun k => v[k]?) := by
    rw [List.map_map]
    exact List.map_congr_left fun k m => (h.2 k (List.mem_range.mp m)).symm
  rw [moved]
  have p := slots_perm (items.map g)
  rw [List.length_map] at p
  exact (p.map _).symm

theorem Placed.ordered (h : Placed g items v) : v.Pairwise fun a b => g a ≤ g b := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj lt
  have len : (items.map g).length = items.length := List.length_map _
  obtain ⟨k,hk,rfl⟩ := onto (xs := items.map g) (s := i) (by rw [len,← h.1]; exact hi)
  obtain ⟨l,hl,rfl⟩ := onto (xs := items.map g) (s := j) (by rw [len,← h.1]; exact hj)
  rw [len] at hk hl
  have a := h.2 k hk
  have b := h.2 l hl
  rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hk,Option.some.injEq] at a
  rw [List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hl,Option.some.injEq] at b
  rw [a,b]
  by_contra bad
  have := slot_order (items.map g) (k := l) (l := k) (by omega) (by omega)
    (.inl (by simp [List.getD_eq_getElem?_getD,hk,hl]; omega))
  omega

/-- There is only one such arrangement. -/
theorem Placed.same {w : List T} (h : Placed g items v) (k : Placed g items w) : v = w := by
  refine List.ext_getElem? fun s => ?_
  by_cases lt : s < items.length
  · obtain ⟨j,hj,rfl⟩ := onto (xs := items.map g) (s := s) (by simpa using lt)
    have hj : j < items.length := by simpa using hj
    rw [h.2 j hj,k.2 j hj]
  · rw [List.getElem?_eq_none (by rw [h.1]; omega),List.getElem?_eq_none (by rw [k.1]; omega)]

/-- **It is what a stable sort gives.** -/
theorem Placed.sorted (h : Placed g items v) : v = items.mergeSort fun a b => decide (g a ≤ g b) := by
  -- Each item with its number: no two are equal then.
  obtain ⟨w,hw⟩ := placeable (fun p : T × Nat => g p.1) items.zipIdx
  have keys : items.zipIdx.map (fun p => g p.1) = items.map g := by
    have := congrArg (List.map g) (List.zipIdx_map_fst (l := items) (i := 0))
    rwa [List.map_map] at this
  have size : w.length = items.length := by rw [hw.1,List.length_zipIdx]
  have at_ : ∀ k (hk : k < items.length), w[slot (items.map g) k]? = some (items[k],k) := fun k hk => by
    rw [← keys,hw.2 k (by simpa using hk)]
    simp [hk]
  have mine : v = w.map Prod.fst := h.same ⟨by simp [size],fun k hk => by rw [List.getElem?_map,at_ k hk]; simp [hk]⟩
  rw [mine,← List.mergeSort_zipIdx]
  congr 1
  let le : T → T → Bool := fun a b => decide (g a ≤ g b)
  have total : ∀ a b : T × Nat, (List.zipIdxLE le a b || List.zipIdxLE le b a) = true := by
    intro a b
    simp only [List.zipIdxLE,le,Bool.or_eq_true]
    split <;> split <;> simp_all <;> omega
  have trans : ∀ a b c : T × Nat, List.zipIdxLE le a b = true → List.zipIdxLE le b c = true → List.zipIdxLE le a c = true := by
    intro a b c
    simp only [List.zipIdxLE,le]
    repeat' split
    all_goals simp_all
    all_goals omega
  refine List.Perm.eq_of_pairwise (le := fun a b => List.zipIdxLE le a b = true) ?_ ?_ (List.pairwise_mergeSort trans total _) (hw.perm.trans (List.mergeSort_perm _ _).symm)
  · intro a b ha hb ab ba
    have number : ∀ p ∈ w, items[p.2]? = some p.1 := fun p m => by
      have := hw.perm.mem_iff.mp m
      exact List.mem_zipIdx_iff_getElem?.mp this
    have eq : a.2 = b.2 := by
      simp only [List.zipIdxLE,le] at ab ba
      repeat' split at ab
      all_goals repeat' split at ba
      all_goals simp_all
      omega
    have one := number a ha
    have two := number b ((hw.perm.trans (List.mergeSort_perm _ _).symm).mem_iff.mpr hb)
    rw [eq,two] at one
    exact Prod.ext (Option.some.inj one).symm eq
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj lt
    obtain ⟨k,hk,rfl⟩ := onto (xs := items.map g) (s := i) (by simp; omega)
    obtain ⟨l,hl,rfl⟩ := onto (xs := items.map g) (s := j) (by simp; omega)
    have hk' : k < items.length := by simpa using hk
    have hl' : l < items.length := by simpa using hl
    have a := at_ k hk'
    have b := at_ l hl'
    rw [List.getElem?_eq_getElem hi,Option.some.injEq] at a
    rw [List.getElem?_eq_getElem hj,Option.some.injEq] at b
    rw [a,b]
    have gk : (items.map g).getD k 0 = g items[k] := by simp [List.getD_eq_getElem?_getD,hk']
    have gl : (items.map g).getD l 0 = g items[l] := by simp [List.getD_eq_getElem?_getD,hl']
    have first : g items[k] ≤ g items[l] := by
      by_contra no
      have := slot_order (items.map g) hl hk (.inl (by rw [gk,gl]; omega))
      omega
    have second : g items[l] ≤ g items[k] → k ≤ l := by
      intro up
      by_contra no
      have := slot_order (items.map g) hl hk (.inr ⟨by rw [gk,gl]; omega,by omega⟩)
      omega
    simp only [List.zipIdxLE,le,first,decide_true,ite_true]
    split
    · rename_i up; simpa using second (by simpa using up)
    · rfl

/-- The items of one bucket. -/
def bucket (g : T → Nat) (v : List T) (b : Nat) : List T := v.filter fun x => g x = b

theorem below_perm (h : v.Perm items) (b : Nat) : below (v.map g) b = below (items.map g) b := (h.map g).countP_eq _

theorem bucket_length (v : List T) (b : Nat) : below (v.map g) (b+1) = below (v.map g) b + (bucket g v b).length := by
  rw [below_succ,bucket,← List.countP_eq_length_filter,List.count,List.countP_map]
  congr 2

/-- Items in the order of their buckets are the buckets one after another. -/
theorem buckets_join (n : Nat) : ∀ v : List T, v.Pairwise (fun a b => g a ≤ g b) → (∀ x ∈ v, g x < n) →
    ((List.range n).map (bucket g v)).flatten = v := by
  have upto : ∀ (n : Nat) (v : List T), v.Pairwise (fun a b => g a ≤ g b) →
      ((List.range n).map (bucket g v)).flatten = v.filter fun x => g x < n := by
    intro n
    induction n with
    | zero => intro v _; simp
    | succ n ih =>
      intro v order
      rw [List.range_succ,List.map_append,List.flatten_append,ih v order]
      simp only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil,bucket]
      induction v with
      | nil => rfl
      | cons x xs hx =>
        rw [List.pairwise_cons] at order
        have rest := hx order.2
        by_cases lt : g x < n
        · simp only [List.filter_cons,lt,decide_true,ite_true,show ¬ g x = n by omega,decide_false,Bool.false_eq_true,ite_false,
            show g x < n+1 by omega,List.cons_append,rest]
        · have none : xs.filter (fun y => g y < n) = [] := by
            rw [List.filter_eq_nil_iff]
            intro y m
            have := order.1 y m
            simp; omega
          rw [none,List.nil_append] at rest
          by_cases eq : g x = n
          · simp only [List.filter_cons,eq,decide_true,ite_true,decide_false,Bool.false_eq_true,ite_false,none,List.nil_append,
              Nat.lt_irrefl,Nat.lt_succ_self,rest]
          · simp only [List.filter_cons,lt,eq,decide_false,Bool.false_eq_true,ite_false,none,List.nil_append,
              show ¬ g x < n+1 by omega,rest]
  intro v order all
  rw [upto n v order]
  exact List.filter_eq_self.mpr fun x m => by simpa using all x m

/-- Each bucket sorted: all of them are. `after a b` says that `a` can't come before `b`. -/
theorem join_sorted {after : T → T → Prop} (apart : ∀ a b, g a < g b → ¬ after a b) (n : Nat) (new : Nat → List T)
    (each : ∀ b < n, (new b).Perm (bucket g v b) ∧ (new b).Pairwise fun a b => ¬ after a b)
    (order : v.Pairwise fun a b => g a ≤ g b) (all : ∀ x ∈ v, g x < n) :
    ((List.range n).map new).flatten.Perm v ∧ ((List.range n).map new).flatten.Pairwise fun a b => ¬ after a b := by
  have home : ∀ b < n, ∀ x ∈ new b, g x = b := fun b hb x m => by
    have := (each b hb).1.mem_iff.mp m
    simp only [bucket,List.mem_filter,decide_eq_true_iff] at this
    exact this.2
  constructor
  · have joined := buckets_join (g := g) n v order all
    refine List.Perm.trans ?_ (List.Perm.of_eq joined)
    have some_ : ∀ k ≤ n, ((List.range k).map new).flatten.Perm ((List.range k).map (bucket g v)).flatten := by
      intro k
      induction k with
      | zero => exact fun _ => .refl _
      | succ k ih =>
        intro le
        rw [List.range_succ,List.map_append,List.map_append,List.flatten_append,List.flatten_append]
        exact (ih (by omega)).append (by simpa using (each k (by omega)).1)
    exact some_ n (Nat.le_refl _)
  · rw [List.pairwise_flatten]
    refine ⟨fun l m => ?_,?_⟩
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp m
      exact (each b (List.mem_range.mp hb)).2
    · rw [List.pairwise_map]
      refine List.pairwise_lt_range.imp_of_mem fun {a b} ha hb lt x hx y hy => apart x y ?_
      rw [home a (List.mem_range.mp ha) x hx,home b (List.mem_range.mp hb) y hy]; exact lt

end SortedLists
