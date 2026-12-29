import DriverMissingWalkTable

/-! Move from per-shard buffers to the pre-settlement vector. A row
conversion is pointwise, so one field proof for a converted row suffices
for every successful pair of walk and assignment reads. -/
namespace LinkReference.Equivalence.DriverMissingWalk
variable {α β : Type} (rows : Nat → List α) (copy : α → β)

def prefixRows (s : Nat) := (List.range s).flatMap rows
def base (s : Nat) := (prefixRows rows s).length
def shown (s n : Nat) := if s < 16 then (rows s)[n]? else none
def joined := (prefixRows rows 16).map copy

theorem routed {s n h} (atH : shown rows s n = some h) : s < 16 := by
  unfold shown at atH
  split at atH
  · assumption
  · cases atH

theorem slot {s n h} (atH : shown rows s n = some h) :
    (joined rows copy)[base rows s + n]? = some (copy h) := by
  have lt := routed rows atH
  rw [shown,ite_eq_left lt] at atH
  have inside := (List.getElem?_eq_some_iff.mp atH).1
  have split := @List.range_add (s+1) (16-(s+1))
  rw [Nat.add_sub_of_le lt,@List.range_succ s] at split
  rw [joined,List.getElem?_map,prefixRows,split,List.flatMap_append,List.flatMap_append,
    List.flatMap_singleton,List.append_assoc,base,prefixRows,List.getElem?_append_right
      (Nat.le_add_right _ _),Nat.add_sub_cancel_left,List.getElem?_append_left inside,atH]
  rfl

/-- Specialize to visibility and lost_copy for DriverRefusalWork.Copies,
or to strong and rank for the other cross-extraction projections. -/
theorem copies {P : α → β → Prop} (fields : ∀ h, P h (copy h))
    {s n h g} (atH : shown rows s n = some h)
    (atG : (joined rows copy)[base rows s + n]? = some g) : P h g := by
  rw [← Option.some.inj ((slot rows copy atH).symm.trans atG)]
  exact fields h

/-- Reverse direction of BindFinish.Joined, including empty shards. -/
theorem origin {i : Nat} {g} (here : (joined rows copy)[i]? = some g) :
    ∃ s n h, i = base rows s + n ∧ shown rows s n = some h ∧ g = copy h := by
  rw [joined,List.getElem?_map] at here
  obtain ⟨h,atH,rfl⟩ := Option.map_eq_some_iff.mp here
  suffices ∀ k, k ≤ 16 → (prefixRows rows k)[i]? = some h →
      ∃ s n, i = base rows s + n ∧ shown rows s n = some h by
    obtain ⟨s,n,eq,read⟩ := this 16 (by decide) atH
    exact ⟨s,n,h,eq,read,rfl⟩
  intro k
  induction k with
  | zero => simp [prefixRows]
  | succ k ih =>
    intro lt read
    rw [prefixRows,List.range_succ,List.flatMap_append,List.flatMap_singleton] at read
    change (prefixRows rows k ++ rows k)[i]? = some h at read
    by_cases small : i < (prefixRows rows k).length
    · rw [List.getElem?_append_left small] at read
      exact ih (by omega) read
    · have le : (prefixRows rows k).length ≤ i := by omega
      rw [List.getElem?_append_right le] at read
      exact ⟨k,i - base rows k,(Nat.add_sub_of_le le).symm,by
        rw [shown,ite_eq_left (show k < 16 from lt)]
        exact read⟩

def expected (route : String → Nat) (s : Nat) : List (List (Option Nat)) :=
  [(if route "_start" = s then [some 1] else []) ++
    (if route "g" = s then [some 2] else []),
   if route "f" = s then [some 1] else []]

private def count (route : String → Nat) (s : Nat) :=
  (if route "_start" < s then 1 else 0) + (if route "g" < s then 1 else 0) +
    (if route "f" < s then 1 else 0)

private theorem step (r : String → Nat) (s : Nat) :
    count r s + (expected r s).flatten.length = count r (s+1) := by
  have one (i : Nat) :
      (if i < s then 1 else 0) + (if i = s then 1 else 0) = (if i < s+1 then 1 else 0) := by
    by_cases e : i = s <;> by_cases l : i < s <;> simp [e,l] <;> omega
  simp only [count,expected,List.flatten_cons,List.flatten_nil,List.length_append,
    List.length_nil,Nat.add_zero,apply_ite List.length,List.length_cons,Nat.zero_add]
  have a := one (r "_start")
  have b := one (r "g")
  have c := one (r "f")
  omega

/-- Empty shards consume no slots. Collisions still charge each physical
symbol only once, including the undefined occurrence in the first file. -/
theorem capacity {route : String → Nat}
    (bounded : ∀ s, s < 16 → (rows s).length ≤ (expected route s).flatten.length) :
    (joined rows copy).length ≤ 3 := by
  have bound (s : Nat) (small : s ≤ 16) : (prefixRows rows s).length ≤ count route s := by
    induction s with
    | zero => simp [prefixRows]
    | succ s ih =>
      rw [prefixRows,List.range_succ,List.flatMap_append,List.flatMap_singleton,
        List.length_append,← step]
      exact Nat.add_le_add (ih (by omega)) (bounded s small)
  rw [joined,List.length_map]
  refine Nat.le_trans (bound 16 (by decide)) ?_
  unfold count
  repeat' first | split | decide

#print axioms slot
#print axioms origin
#print axioms copies
#print axioms capacity
end LinkReference.Equivalence.DriverMissingWalk
