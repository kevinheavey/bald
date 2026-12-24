import FirstUses
/-! Slots in a row: each key gets the next free place, in the order of first use. -/
namespace SlotPlaces
open FirstUses
variable {α : Type} [DecidableEq α] (size : α → Nat)

/-- The keys with their places, from `at_` on without gaps. -/
def laid (at_ : Nat) : List α → List (α × Nat)
  | [] => []
  | k::l => (k,at_) :: laid (at_+size k) l

/-- The bytes that the slots of these keys take. -/
def total (l : List α) : Nat := (l.map size).sum

omit [DecidableEq α] in
theorem laid_append : ∀ (a b : List α) (n : Nat), laid size n (a++b) = laid size n a ++ laid size (n+total size a) b
  | [], _, _ => by simp [laid,total]
  | k::a, b, n => by simp [laid,laid_append a b,total,Nat.add_assoc]

omit [DecidableEq α] in
theorem total_append (a b : List α) : total size (a++b) = total size a + total size b := by simp [total]

omit [DecidableEq α] in
theorem laid_keys : ∀ (l : List α) (n : Nat), (laid size n l).map (·.1) = l
  | [], _ => rfl
  | k::l, n => by simp [laid,laid_keys l]

omit [DecidableEq α] in
theorem laid_length (l : List α) (n : Nat) : (laid size n l).length = l.length := by
  rw [← List.length_map (f := (·.1)),laid_keys]

omit [DecidableEq α] in
/-- Every slot lies in the room of all. -/
theorem laid_within : ∀ {l : List α} {n : Nat} {k : α} {p : Nat}, (k,p) ∈ laid size n l → k ∈ l ∧ n ≤ p ∧ p + size k ≤ n + total size l
  | [], _, _, _, h => by simp [laid] at h
  | j::l, n, k, p, h => by
    rcases List.mem_cons.1 h with e | h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.injEq .. ▸ e
      exact ⟨List.mem_cons_self,Nat.le_refl _,by simp [total]⟩
    · have ⟨a,b,c⟩ := laid_within h
      refine ⟨List.mem_cons_of_mem _ a,by omega,?_⟩
      simp only [total,List.map_cons,List.sum_cons] at c ⊢
      omega

omit [DecidableEq α] in
/-- No two slots share a byte, and the earlier one comes first. -/
theorem laid_apart : ∀ (l : List α) (n : Nat), (laid size n l).Pairwise fun a b => a.2 + size a.1 ≤ b.2
  | [], _ => List.Pairwise.nil
  | _::l, _ => List.pairwise_cons.2 ⟨fun _ h => (laid_within size h).2.1,laid_apart l _⟩

/-- Where a key has its slot. -/
def place (n : Nat) (l : List α) (k : α) : Option Nat := ((laid size n l).find? (·.1 = k)).map (·.2)

theorem place_append (a b : List α) (n : Nat) (k : α) :
    place size n (a++b) k = (place size n a k).or (place size (n+total size a) b k) := by
  unfold place
  rw [laid_append,List.find?_append]
  cases (laid size n a).find? (·.1 = k) <;> simp

theorem place_none {n : Nat} {l : List α} {k : α} : place size n l k = none ↔ k ∉ l := by
  unfold place
  rw [Option.map_eq_none_iff,List.find?_eq_none]
  constructor
  · intro h m
    rw [← laid_keys size l n,List.mem_map] at m
    obtain ⟨x,a,b⟩ := m
    exact h x a (by simpa using b)
  · intro h x m e
    exact h (by have := (laid_within size (k := x.1) (p := x.2) m).1; simpa [of_decide_eq_true e] using this)

theorem place_mem {n : Nat} {l : List α} {k : α} {p : Nat} (h : place size n l k = some p) : (k,p) ∈ laid size n l := by
  unfold place at h
  obtain ⟨x,a,b⟩ := Option.map_eq_some_iff.1 h
  have c := List.find?_some a
  have := List.mem_of_find?_eq_some a
  obtain ⟨y,q⟩ := x
  simp only [decide_eq_true_eq] at c
  subst c b
  exact this

/-- Without repeats, each key has the one place that the list gives it. -/
theorem place_of_mem {n : Nat} {l : List α} (once : l.Nodup) {k : α} {p : Nat} (h : (k,p) ∈ laid size n l) : place size n l k = some p := by
  cases e : place size n l k with
  | none => exact absurd (laid_within size h).1 ((place_none size).1 e)
  | some q =>
    have m := place_mem size e
    rw [← laid_keys size l n] at once
    have inj : ∀ {m : List (α × Nat)}, (m.map (·.1)).Nodup → (k,q) ∈ m → (k,p) ∈ m → q = p := by
      intro m
      induction m with
      | nil => intro _ h; simp at h
      | cons x m ih =>
        intro once a b
        have ⟨new,rest⟩ := List.nodup_cons.1 once
        rcases List.mem_cons.1 a with a | a <;> rcases List.mem_cons.1 b with b | b
        · exact (Prod.mk.inj (a.trans b.symm)).2
        · exact absurd (by rw [← a]; exact List.mem_map_of_mem (f := (·.1)) b) new
        · exact absurd (by rw [← b]; exact List.mem_map_of_mem (f := (·.1)) a) new
        · exact ih rest a b
    rw [inj once m h]

/-- After one more use the key has its old place, or the next free one. -/
theorem place_push (l : List α) (n : Nat) (x k : α) : place size n (firsts (l++[x])) k =
    if x ∈ l then place size n (firsts l) k else (place size n (firsts l) k).or (if x = k then some (n+total size (firsts l)) else none) := by
  rw [firsts_push]
  split
  · rfl
  · rw [place_append]
    congr 1
    unfold place laid
    simp [laid,List.find?]
    split <;> simp_all

end SlotPlaces
