import DynRuntimeElf

/-! A finite contract for callers not yet linked. Two libraries may
place symbols differently and interleave unrelated hash chains in any
order. Preserve the relative order and multiplicity of rows with the
same spelling, including legacy and hidden version flags. -/
namespace LinkHistoryLookup
open Relr.Dynamic

def erase (s : Symbol) : Symbol := {s with addr := 0}

def chain (xs : List Symbol) (n : NameBytes) :=
  (xs.filter (·.name == n)).map erase

def Same (xs ys : List Symbol) := ∀ n, chain xs n = chain ys n

def test (xs ys : List Symbol) :=
  (xs ++ ys).all (fun s => chain xs s.name == chain ys s.name)

private theorem absent {xs : List Symbol} {n : NameBytes} (h : ∀ s ∈ xs, s.name ≠ n) :
    chain xs n = [] := by
  unfold chain
  rw [List.filter_eq_nil_iff.mpr (by simpa using h)]
  rfl

theorem complete (xs ys : List Symbol) : test xs ys = true ↔ Same xs ys := by
  simp only [test,List.all_eq_true,beq_iff_eq]
  constructor
  · intro h n
    by_cases present : ∃ s ∈ xs ++ ys, s.name = n
    · obtain ⟨s,row,rfl⟩ := present
      exact h _ row
    · rw [absent (fun s m eq => present ⟨s,List.mem_append_left _ m,eq⟩),
        absent (fun s m eq => present ⟨s,List.mem_append_right _ m,eq⟩)]
  · exact fun h s _ => h s.name

variable {xs ys us vs : List Symbol}

theorem Same.append (left : Same xs ys) (right : Same us vs) : Same (xs ++ us) (ys ++ vs) := by
  intro n
  simp only [chain,List.filter_append,List.map_append]
  change chain xs n ++ chain us n = chain ys n ++ chain vs n
  rw [left n,right n]

theorem Same.context (h : Same xs ys) (before after : List Symbol) :
    Same (before ++ xs ++ after) (before ++ ys ++ after) :=
  Same.append (Same.append (fun _ => rfl) h) (fun _ => rfl)

private theorem narrow (xs : List Symbol) (n : NameBytes) (p : Symbol → Bool)
    (stable : ∀ s, p (erase s) = p s) (miss : ∀ s, s.name ≠ n → p s = false) :
    (chain xs n).filter p = (xs.filter p).map erase := by
  rw [chain,List.filter_map,List.filter_filter]
  apply congrArg (List.map erase)
  apply List.filter_congr
  intro s _
  by_cases eq : s.name = n
  · simp [eq,stable]
  · simp [eq,miss s eq]

private theorem first (xs : List Symbol) (r : Symbol) (owner : NameBytes) :
    (chain xs r.name).find? (immediate owner (erase r)) =
      (xs.find? (immediate owner r)).map erase := by
  change (chain xs r.name).find? (immediate owner r) = _
  rw [← List.head?_filter,← List.head?_filter,
    narrow xs _ _ (fun _ => rfl) (fun _ h => by simp [immediate,h]),List.head?_map]

private theorem fallback (xs : List Symbol) (r : Symbol) (owner : NameBytes) :
    (chain xs r.name).filter (deferred owner (erase r)) =
      (xs.filter (deferred owner r)).map erase :=
  narrow xs r.name (deferred owner r) (fun _ => rfl) (fun _ h => by simp [deferred,h])

theorem object (xs : List Symbol) (r : Symbol) (owner : NameBytes) :
    pick (chain xs r.name) (erase r) owner = (pick xs r owner).map erase := by
  rw [pick,pick,first,fallback]
  cases xs.find? (immediate owner r) with
  | some => rfl
  | none =>
    cases xs.filter (deferred owner r) with
    | nil => rfl
    | cons _ more => cases more <;> rfl

theorem external (xs : List Symbol) (r : Symbol) (owner : NameBytes) :
    provider (chain xs r.name) (erase r) owner = (provider xs r owner).map erase := by
  rw [provider,provider,object]
  cases pick xs r owner with
  | none => rfl
  | some s =>
    change (if externalRow s then some (erase s) else none) =
      (if externalRow s then some s else none).map erase
    split <;> rfl

private theorem order (xs : List Symbol) (r : Symbol) :
    owners (chain xs r.name) (erase r) = owners xs r := by
  have eq : ((chain xs r.name).filter (·.name == (erase r).name)).map Symbol.owner =
      (xs.filter (·.name == r.name)).map Symbol.owner := by
    rw [narrow xs _ _ (fun _ => rfl) (by intro s h; simpa [erase] using h),List.map_map]
    rfl
  unfold owners
  rw [eq]
  rfl

theorem all (xs : List Symbol) (r : Symbol) :
    candidates (chain xs r.name) (erase r) = (candidates xs r).map erase := by
  rw [candidates,candidates,order,List.map_filterMap]
  exact congrArg (fun f => (owners xs r).filterMap f) (funext (external xs r))

theorem projection (dw : Bool) (xs : List Symbol) (r : Symbol) :
    search dw (chain xs r.name) (erase r) = (search dw xs r).map erase := by
  unfold search
  simp only [all,List.find?_map,List.head?_map]
  cases dw <;> simp only [Bool.false_eq_true,↓reduceIte,Option.map_or] <;> rfl

/-- Both normal lookup and LD_DYNAMIC_WEAK agree for any future
request. The requesting program can itself move, and may use
DF_SYMBOLIC, an explicit version or no version table. -/
theorem Same.search (h : Same xs ys) (dw : Bool) {r t : Symbol} (ref : erase r = erase t) :
    (Relr.Dynamic.search dw xs r).map erase = (Relr.Dynamic.search dw ys t).map erase := by
  have name : r.name = t.name := by simpa [erase] using congrArg Symbol.name ref
  rw [← projection,← projection,ref,name,h]

end LinkHistoryLookup
