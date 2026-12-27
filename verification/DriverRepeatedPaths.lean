import SelectionStage

/-! File identities in the selection check. Ordinals count earlier equal
paths, even when other inputs or linker-generated files intervene. -/

namespace SystemLink.Stages.Chosen
open Std Meaning

private theorem snocInduction {P : List String → Prop} (xs : List String)
    (nil : P []) (step : ∀ ys x, P ys → P (ys ++ [x])) : P xs := by
  suffices ∀ ys : List String, P ys.reverse by simpa using this xs.reverse
  intro ys
  induction ys with
  | nil => exact nil
  | cons x ys ih => simpa using step _ x ih

private def scan (xs : List String) :=
  xs.foldl (init := (([] : List Unit), ({} : HashMap String Nat))) fun (out, seen) x =>
    let n := seen.getD x 0
    ((x, n) :: out, seen.insert x (n + 1))

private theorem seen_count (xs : List String) (x : String) :
    (scan xs).2.getD x 0 = xs.count x := by
  induction xs using snocInduction generalizing x with
  | nil => simp [scan]
  | step ys y ih =>
    simp only [scan, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [HashMap.getD_insert, List.count_append, List.count_singleton]
    by_cases h : y = x <;> simp [h, ih]

theorem numbered_snoc (xs : List String) (x : String) :
    numbered (xs ++ [x]) = numbered xs ++ [(x, xs.count x)] := by
  rw [← seen_count]
  simp [numbered, scan, List.foldl_append]

theorem numbered_length (xs : List String) : (numbered xs).length = xs.length := by
  induction xs using snocInduction with
  | nil => rfl
  | step ys y ih => simp [numbered_snoc, ih]

theorem numbered_get (xs : List String) (i : Nat) (hi : i < xs.length) :
    (numbered xs)[i]? = some (xs[i], (xs.take i).count xs[i]) := by
  induction xs using snocInduction with
  | nil => simp at hi
  | step ys y ih =>
    rw [numbered_snoc]
    by_cases h : i < ys.length
    · rw [List.getElem?_append_left (by rwa [numbered_length]), List.getElem_append_left h,
        List.take_append_of_le_length (Nat.le_of_lt h), ih h]
    · simp only [List.length_append, List.length_singleton] at hi
      have e : i = ys.length := by omega
      subst i
      rw [List.getElem?_append_right (by simp [numbered_length]), List.getElem_append_right (by omega)]
      simp [numbered_length]

private theorem numbered_bound (xs : List String) (u : Unit) (h : u ∈ numbered xs) :
    u.2 < xs.count u.1 := by
  induction xs using snocInduction with
  | nil => simp [numbered] at h
  | step ys y ih =>
    simp only [numbered_snoc, List.mem_append, List.mem_singleton] at h
    rw [List.count_append]
    rcases h with h | rfl
    · exact Nat.lt_add_right _ (ih h)
    · simp

theorem numbered_nodup (xs : List String) : (numbered xs).Nodup := by
  induction xs using snocInduction with
  | nil => exact List.nodup_nil
  | step ys y ih =>
    rw [numbered_snoc, List.nodup_append]
    refine ⟨ih, by simp, ?_⟩
    intro a ha b hb e
    subst a
    obtain rfl := List.mem_singleton.mp hb
    exact Nat.lt_irrefl _ (numbered_bound _ _ ha)

theorem numbered_filter (xs : List String) (keep : String → Bool) :
    numbered (xs.filter keep) = (numbered xs).filter (fun u => keep u.1) := by
  induction xs using snocInduction with
  | nil => rfl
  | step ys y ih =>
    cases h : keep y with
    | false => simp [List.filter_append, numbered_snoc, h, ih]
    | true => simp [List.filter_append, numbered_snoc, h, ih, List.count_filter h]

private theorem perm_of_cover {xs ys : List Unit} (nd : xs.Nodup)
    (len : ys.length = xs.length) (sub : xs ⊆ ys) : ys.Perm xs := by
  induction xs generalizing ys with
  | nil => simp_all
  | cons x xs ih =>
    have hx := sub List.mem_cons_self
    have e := List.perm_cons_erase hx
    rw [List.nodup_cons] at nd
    refine e.trans (.cons x (ih nd.2 ?_ ?_))
    · have := e.length_eq
      simp only [List.length_cons] at len this
      omega
    · intro a ha
      have ne : a ≠ x := by rintro rfl; exact nd.1 ha
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ ha))

private theorem files_iff (xs ys : List Unit) (nd : xs.Nodup) :
    (ys.length == xs.length && xs.all (HashSet.ofList ys).contains) = true ↔ ys.Perm xs := by
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, HashSet.contains_iff_mem,
    HashSet.mem_ofList, List.contains_iff_mem]
  exact ⟨fun h => perm_of_cover nd h.1 (fun {_} => h.2 _),
    fun h => ⟨h.length_eq, fun _ ha => h.symm.subset ha⟩⟩

variable (p : Selection) (c : Chosen)

/-- The identity at an original source index, before any filtering. -/
def occurrence (i : Nat) (hi : i < p.link.source.files.size) : Unit :=
  let path := p.link.source.files[i].path
  (path, ((p.link.source.files.toList.take i).map (·.path)).count path)

theorem units_get (i : Nat) (hi : i < p.link.source.files.size) :
    (units p)[i]? = some (occurrence p i hi) := by
  unfold units
  rw [List.getElem?_toArray, numbered_get _ _ (by simpa using hi)]
  simp [occurrence]

theorem called_eq (i : Nat) (hi : i < p.link.source.files.size) :
    called p i = occurrence p i hi := by
  obtain ⟨h, e⟩ := Array.getElem?_eq_some_iff.mp (units_get p i hi)
  exact (getElem!_pos _ i h).trans e

theorem called_inj {i j : Nat} (hi : i < p.link.source.files.size)
    (hj : j < p.link.source.files.size) : called p i = called p j ↔ i = j := by
  refine ⟨fun e => ?_, by rintro rfl; rfl⟩
  have eq : (units p)[i]? = (units p)[j]? := by
    rw [units_get p i hi, units_get p j hj, ← called_eq, ← called_eq, e]
  simp only [units, List.getElem?_toArray] at eq
  exact (numbered_nodup _).eq_of_getElem?_eq (by simpa [numbered_length] using hi) eq

def regularPath (path : String) : Bool := !(path.startsWith "<" || path == "--defsym")

/-- The files check allows reordering, but each regular identity must
appear exactly once, with its ordinal from the unfiltered source. -/
theorem sameFiles_iff_perm :
    c.sameFiles p = true ↔ c.files.Perm ((units p).toList.filter fun u => regularPath u.1) := by
  unfold sameFiles units
  rw [files_iff _ _ (numbered_nodup _), List.toList_toArray, ← numbered_filter]
  simp only [Array.toList_map, Array.toList_filter, List.filter_map]
  rfl

theorem sameFiles_lookup (ok : c.sameFiles p = true) (i : Nat)
    (hi : i < p.link.source.files.size) :
    occurrence p i hi ∈ c.files ↔ added p.link.source.files[i] = false := by
  rw [(sameFiles_iff_perm p c).mp ok |>.mem_iff, List.mem_filter]
  have mem : occurrence p i hi ∈ (units p).toList :=
    List.mem_of_getElem? (by rw [Array.getElem?_toList, units_get p i hi])
  rw [and_iff_right mem]
  simp [occurrence, regularPath, added]

/-- A regular input has a unique position in the report. Its position
there can differ from its source index. -/
theorem sameFiles_unique (ok : c.sameFiles p = true) (i : Nat)
    (hi : i < p.link.source.files.size) (reg : added p.link.source.files[i] = false) :
    ∃ j : Nat, c.files[j]? = some (occurrence p i hi) ∧
      ∀ k : Nat, c.files[k]? = some (occurrence p i hi) → k = j := by
  obtain ⟨j, hj⟩ := List.getElem?_of_mem ((sameFiles_lookup p c ok i hi).mpr reg)
  have nd : c.files.Nodup := ((sameFiles_iff_perm p c).mp ok).symm.nodup (by
    rw [units, List.toList_toArray]
    exact (numbered_nodup _).filter _)
  refine ⟨j, hj, fun k hk => ?_⟩
  exact nd.eq_of_getElem?_eq (List.getElem?_eq_some_iff.mp hk).choose (hk.trans hj.symm)

variable {p c}

theorem Fits.regular_file (fits : c.Fits p) {i : Nat} (hi : i < p.link.source.files.size)
    (reg : added p.link.source.files[i] = false) : called p i ∈ c.files := by
  have ok : c.sameFiles p = true := fits _ (List.getElem_mem (l := c.conditions p) (n := 0)
    (by simp [conditions]))
  rw [called_eq p i hi]
  exact (sameFiles_lookup p c ok i hi).mpr reg

theorem Fits.regular_home (fits : c.Fits p) {k : Key} (used : k ∈ c.used p)
    {i n off : Nat} (loc : p.link.place k = .inside i n off)
    (hi : i < p.link.source.files.size) (reg : added p.link.source.files[i] = false) :
    c.homes[p.link.name k]? = some (.inside (occurrence p i hi) n off) := by
  have ordinary : p.link.source.files[i].path ≠ "<common>" := by
    intro e
    simp [added, e] at reg
  rw [fits.home used, ← called_eq p i hi]
  simp [Chosen.home, homeIn, loc, getElem!_pos p.link.source.files i hi, ordinary, called]

/-- Even a different occurrence of the very same path cannot stand
in for the defining input. -/
theorem Fits.home_index (fits : c.Fits p) {k : Key} (used : k ∈ c.used p)
    {i j n off : Nat} (loc : p.link.place k = .inside i n off)
    (hi : i < p.link.source.files.size) (reg : added p.link.source.files[i] = false)
    (hj : j < p.link.source.files.size) :
    c.homes[p.link.name k]? = some (.inside (called p j) n off) ↔ i = j := by
  rw [fits.regular_home used loc hi reg, ← called_eq p i hi]
  simp [called_inj p hi hj]

end SystemLink.Stages.Chosen
