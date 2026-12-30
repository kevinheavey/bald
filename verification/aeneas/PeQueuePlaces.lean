import PeQueueSorted
import Mathlib.Data.List.Induction

/-! Which of a library's entries load a member at once, by their places. Bald finds the places of all large libraries together and sorts them. -/
namespace PeQueue
namespace State
variable {α : Type}

/-- The names of some offers. -/
def ids (xs : List (Nat × Member)) : List Nat := xs.map (·.1)

theorem ids_cons (x : Nat × Member) (xs : List (Nat × Member)) (id : Nat) : id ∈ ids (x::xs) ↔ id = x.1 ∨ id ∈ ids xs := by simp [ids]

theorem ids_append (xs ys : List (Nat × Member)) (id : Nat) : id ∈ ids (xs ++ ys) ↔ id ∈ ids xs ∨ id ∈ ids ys := by simp [ids]

theorem due_offers (xs : List (Nat × Member)) : ∀ (s : State) (id : Nat), (xs.foldl offer s).due id = (s.due id && !decide (id ∈ ids xs)) := by
  induction xs with
  | nil => simp [ids]
  | cons x xs ih =>
    intro s id
    rw [List.foldl_cons,ih,due_offer,Bool.eq_iff_iff]
    simp only [ids_cons,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,not_or,and_assoc]

/-- The offer in this place loads its member at once. -/
def wanted (s : State) (xs : List (Nat × Member)) (i : Nat) : Bool := match xs[i]? with
  | some x => s.due x.1 && !decide (x.1 ∈ ids (xs.take i))
  | none => false

theorem fetches_snoc (xs : List (Nat × Member)) (x : Nat × Member) : ∀ s : State, s.fetches (xs ++ [x]) = s.fetches xs ++ if (xs.foldl offer s).due x.1 then [x] else [] := by
  induction xs with
  | nil => intro s; rfl
  | cons a xs ih =>
    intro s
    rw [List.cons_append,fetches_cons,fetches_cons,List.foldl_cons,ih]
    split <;> simp

theorem wanted_append (s : State) (xs ys : List (Nat × Member)) (i : Nat) (lt : i < xs.length) : s.wanted (xs ++ ys) i = s.wanted xs i := by
  unfold wanted
  rw [List.getElem?_append_left lt,List.take_append_of_le_length (Nat.le_of_lt lt)]

theorem fetches_places (xs : List (Nat × Member)) (s : State) : s.fetches xs = ((List.range xs.length).filter (s.wanted xs)).filterMap fun i => xs[i]? := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    rw [fetches_snoc,ih,List.length_append,List.length_singleton,List.range_succ,List.filter_append,List.filterMap_append]
    congr 1
    · rw [List.filter_congr (q := s.wanted (xs ++ [x])) fun i mem => (wanted_append s xs [x] i (List.mem_range.mp mem)).symm]
      have : ∀ l : List Nat, (∀ i ∈ l, i < xs.length) → l.filterMap (fun i => xs[i]?) = l.filterMap fun i => (xs ++ [x])[i]? := by
        intro l
        induction l with
        | nil => exact fun _ => rfl
        | cons i l ih =>
          intro small
          rw [List.filterMap_cons,List.filterMap_cons,ih fun j mem => small j (List.mem_cons_of_mem _ mem),List.getElem?_append_left (small i List.mem_cons_self)]
      exact this _ fun i mem => List.mem_range.mp (List.mem_filter.mp mem).1
    · rw [due_offers]
      have : s.wanted (xs ++ [x]) xs.length = (s.due x.1 && !decide (x.1 ∈ ids xs)) := by
        unfold wanted
        rw [List.getElem?_concat_length,List.take_left]
      rw [List.filter_cons,List.filter_nil,this]
      split <;> simp

/-- Which members are loaded depends only on what is due. -/
theorem fetches_due {s t : State} (h : ∀ id, s.due id = t.due id) (xs : List (Nat × Member)) : s.fetches xs = t.fetches xs := by
  have : s.wanted xs = t.wanted xs := by funext i; unfold wanted; simp only [h]
  rw [fetches_places,fetches_places,this]

/-- A part of the offers after others. -/
theorem wanted_part (s : State) (xs ys zs : List (Nat × Member)) (i : Nat) (lt : i < ys.length) :
    s.wanted (xs ++ ys ++ zs) (xs.length + i) = (xs.foldl offer s).wanted ys i := by
  rw [wanted_append _ _ _ _ (by rw [List.length_append]; omega)]
  unfold wanted
  rw [List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left,List.take_length_add_append]
  cases ys[i]? with
  | none => rfl
  | some x =>
    simp only [due_offers]
    rw [Bool.eq_iff_iff]
    simp only [ids_append,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,not_or,and_assoc]

/-- Offers of the same names, the first of each the same. -/
theorem due_same {xs ys : List (Nat × Member)} (h : ∀ id, first ys id = first xs id) {s t : State} (st : ∀ id, s.due id = t.due id) (id : Nat) :
    (ys.foldl offer s).due id = (xs.foldl offer t).due id := by
  have mem : ∀ l : List (Nat × Member), id ∈ ids l ↔ (first l id).isSome = true := fun l => by
    unfold ids first
    rw [List.find?_isSome]
    simp only [List.mem_map,decide_eq_true_eq]
  rw [due_offers,due_offers,st]
  congr 2
  exact decide_eq_decide.mpr (by rw [mem,mem,h])
/-- The places of the offers that load a member at once, each with its name. -/
def spots (s : State) (xs : List (Nat × Member)) : List (Nat × Nat) :=
  ((List.range xs.length).filter (s.wanted xs)).filterMap fun i => xs[i]?.map fun x => (i,x.1)

theorem filterMap_congr {β γ : Type} {f g : β → Option γ} : ∀ {l : List β}, (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | x::l, h => by rw [List.filterMap_cons,List.filterMap_cons,h x List.mem_cons_self,filterMap_congr fun y m => h y (List.mem_cons_of_mem _ m)]

theorem spots_lt {s : State} {xs : List (Nat × Member)} : ∀ p ∈ s.spots xs, ∃ x, xs[p.1]? = some x ∧ p.2 = x.1 ∧ s.wanted xs p.1 = true := by
  intro p mem
  obtain ⟨i,there,is⟩ := List.mem_filterMap.mp mem
  obtain ⟨x,at_,rfl⟩ := Option.map_eq_some_iff.mp is
  exact ⟨x,at_,rfl,(List.mem_filter.mp there).2⟩

theorem spots_sorted (s : State) (xs : List (Nat × Member)) : (s.spots xs).Pairwise fun a b => a.1 < b.1 := by
  unfold spots
  rw [List.pairwise_filterMap]
  refine (List.pairwise_lt_range.filter _).imp fun {i j} lt a is b js => ?_
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp is
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp js
  exact lt

theorem fetches_spots (s : State) (xs : List (Nat × Member)) : s.fetches xs = (s.spots xs).filterMap fun p => xs[p.1]? := by
  rw [fetches_places,spots,List.filterMap_filterMap]
  refine filterMap_congr fun i mem => ?_
  cases h : xs[i]? with
  | none => rfl
  | some x => simp [h]

theorem spots_due {s t : State} (h : ∀ id, s.due id = t.due id) (xs : List (Nat × Member)) : s.spots xs = t.spots xs := by
  have : s.wanted xs = t.wanted xs := by funext i; unfold wanted; simp only [h]
  unfold spots; rw [this]

/-- The places in what follows other offers. -/
theorem spots_append (s : State) (xs ys : List (Nat × Member)) : s.spots (xs ++ ys) = s.spots xs ++ ((xs.foldl offer s).spots ys).map fun p => (xs.length + p.1,p.2) := by
  unfold spots
  rw [List.length_append,List.range_add,List.filter_append,List.filterMap_append]
  congr 1
  · rw [List.filter_congr (q := s.wanted xs) fun i mem => wanted_append s xs ys i (List.mem_range.mp mem)]
    refine filterMap_congr fun i mem => ?_
    rw [List.getElem?_append_left (List.mem_range.mp (List.mem_filter.mp mem).1)]
  · rw [List.filter_map,List.filterMap_map,List.map_filterMap]
    rw [List.filter_congr (q := (xs.foldl offer s).wanted ys) fun i mem => by
      have := wanted_part s xs ys [] i (List.mem_range.mp mem)
      rw [List.append_nil] at this
      exact this]
    refine filterMap_congr fun i mem => ?_
    simp only [Function.comp]
    rw [List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left]
    cases ys[i]? <;> rfl

end State
end PeQueue
