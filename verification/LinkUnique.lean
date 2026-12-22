import Std

/-! Suppress identical global symbols without disturbing the first occurrence
of each one. Local symbols must retain their original multiplicity. -/
namespace LinkUnique
open Std
variable {α : Type} [BEq α] [Hashable α]

private def collect : List α → HashSet α → List α → List α
  | [], _, acc => acc.reverse
  | x :: xs, seen, acc =>
    if seen.contains x then collect xs seen acc
    else collect xs (seen.insert x) (x :: acc)

private theorem collect_eq [LawfulBEq α] (xs : List α) (seen : HashSet α) (acc : List α) :
    collect xs seen acc = acc.reverse ++ (xs.filter (fun x => !seen.contains x)).eraseDups := by
  induction xs generalizing seen acc with
  | nil => simp [collect]
  | cons x xs ih =>
    by_cases hit : x ∈ seen
    · simp [collect,hit,ih]
    · simp [collect,hit,ih,List.eraseDups_cons,List.filter_filter]
      congr 3
      funext y
      have swap : (x == y) = (y == x) := by
        apply Bool.eq_iff_iff.mpr
        rw [beq_iff_eq,beq_iff_eq,eq_comm]
      rw [swap]

def first (xs : List α) : List α := collect xs ∅ []

theorem first_eq [LawfulBEq α] (xs : List α) : first xs = xs.eraseDups := by
  rw [first,collect_eq,List.reverse_nil,List.nil_append,List.filter_eq_self.mpr (by simp)]

end LinkUnique
