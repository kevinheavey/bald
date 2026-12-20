import DynOrderInput
import DynOrderMir

/-! A stable parallel partition and per-bucket stable sort. The number
of ranges and the division of the input into worker chunks are arbitrary. -/
namespace Relr.Dynamic.Order
variable {α : Type} (cat : α → Nat) (xs : List α)

def bucket (c : Nat) := xs.filter (fun a => cat a == c)
def lower (c : Nat) := xs.filter (fun a => decide (cat a < c))

/-- Concatenation of the runs after independent local processing. -/
def ranges (process : List α → List α) : Nat → List α
  | 0 => []
  | c+1 => ranges process c ++ process (bucket cat xs c)

private theorem split (c : Nat) :
    (lower cat xs c ++ bucket cat xs c).Perm (lower cat xs (c+1)) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    by_cases less : cat x < c
    · simpa [lower,bucket,less,show cat x ≠ c by omega,show cat x < c+1 by omega] using
        ih.cons x
    by_cases eq : cat x = c
    · simpa [lower,bucket,eq] using
        List.perm_middle.trans (ih.cons x)
    · simpa [lower,bucket,less,eq,show ¬cat x < c+1 by omega] using ih

theorem range_perm (process : List α → List α)
    (perm : ∀ ys, (process ys).Perm ys) (n : Nat) :
    (ranges cat xs process n).Perm (lower cat xs n) := by
  induction n with
  | zero => simp [ranges,lower]
  | succ c ih =>
    rw [ranges]
    exact (ih.append (perm _)).trans (split cat xs c)

theorem permutation (process : List α → List α)
    (perm : ∀ ys, (process ys).Perm ys) {n : Nat} (bound : ∀ x ∈ xs, cat x < n) :
    (ranges cat xs process n).Perm xs := by
  have all : lower cat xs n = xs :=
    List.filter_eq_self.mpr fun x hx => decide_eq_true (bound x hx)
  simpa only [all] using range_perm cat xs process perm n

def partition (n : Nat) := ranges cat xs id n

theorem base (c : Nat) : (partition cat xs c).length = (lower cat xs c).length :=
  (range_perm cat xs id (fun _ => .refl _) c).length_eq

theorem starts (cs : List (List α)) (c : Nat) :
    ((cs.map fun chunk => (bucket cat chunk c).length * Mir.countStep).foldr Nat.add 0) =
      (bucket cat cs.flatten c).length := by
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    rw [List.map_cons,List.foldr_cons,ih]
    simp [bucket,Mir.countStep]

private theorem cut {c n : Nat} (h : c < n) :
    ∃ tail, partition cat xs n =
      partition cat xs c ++ bucket cat xs c ++ tail := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases eq : c = n
    · subst c; exact ⟨[], by simp [partition,ranges]⟩
    obtain ⟨ys,hy⟩ := ih (by omega)
    change ∃ _, partition cat xs n ++ bucket cat xs n = _
    rw [hy]
    exact ⟨ys ++ bucket cat xs n, by simp⟩

def position (all prior : List α) (c : Nat) :=
  (lower cat all c).length + (bucket cat prior c).length

theorem chunk_position (all : List α) (prior : List (List α)) (within : List α) (c : Nat) :
    (partition cat all c).length +
      (prior.map fun chunk => (bucket cat chunk c).length * Mir.countStep).foldr Nat.add 0 +
      (bucket cat within c).length * Mir.scatterStep =
    position cat all (prior.flatten ++ within) c := by
  rw [starts,base]
  simp [Mir.scatterStep,position,bucket,Nat.add_assoc]

theorem scatter (pre post : List α) (x : α) {n : Nat} (h : cat x < n) :
    let all := pre ++ x :: post
    (partition cat all n)[position cat all pre (cat x)]? = some x := by
  let all := pre ++ x :: post
  obtain ⟨tail,hcut⟩ := cut cat all h
  change (partition cat all n)[position cat all pre (cat x)]? = _
  have b : bucket cat all (cat x) = bucket cat pre (cat x) ++ x :: bucket cat post (cat x) := by
    simp [all,bucket]
  rw [hcut,b,← List.append_assoc,List.append_assoc]
  rw [position,← base cat all,List.getElem?_append_right (by simp)]
  simp

theorem bounds (all prior : List α) (c : Nat)
    (proper : (bucket cat prior c).length < (bucket cat all c).length) :
    (partition cat all c).length ≤ position cat all prior c ∧
    position cat all prior c < (partition cat all (c+1)).length := by
  change _ ∧ _ < (partition cat all c ++ bucket cat all c).length
  rw [List.length_append,base,position]
  omega

theorem disjoint (all left right : List α) (c d : Nat) (lt : c < d)
    (proper : (bucket cat left c).length < (bucket cat all c).length) :
    position cat all left c < position cat all right d := by
  obtain ⟨ys,h⟩ := cut cat all lt
  have a := (bounds cat all left c proper).2
  have b : (partition cat all d).length =
      (partition cat all (c+1)).length + ys.length := by rw [h,List.length_append]; rfl
  change _ < (lower cat all d).length + (bucket cat right d).length
  rw [← base]
  omega

theorem distinct (all pre mid : List α) (x : α) :
    position cat all pre (cat x) < position cat all (pre ++ x :: mid) (cat x) := by
  simp [position,bucket]

end Relr.Dynamic.Order
