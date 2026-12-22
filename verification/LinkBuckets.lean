import Std

/-! Group ELF rows once by a numeric key. Keep the file order inside
each bucket, including duplicate keys and repeated identical records. -/
namespace LinkBuckets
open Std
variable {α : Type}

abbrev Table (α : Type) := HashMap Nat (List α)

def get (t : Table α) (k : Nat) := t[k]?.getD []

def build (key : α → Nat) (rows : List α) : Table α :=
  rows.foldr (fun a t => t.insert (key a) (a :: get t (key a))) {}

theorem exact_rows (key : α → Nat) (rows : List α) (k : Nat) :
    get (build key rows) k = rows.filter (fun a => key a == k) := by
  induction rows with
  | nil => simp [build,get]
  | cons x xs ih =>
    simp only [get,build,List.foldr_cons,HashMap.getElem?_insert,List.filter_cons] at *
    by_cases same : key x = k
    · simp [same,ih]
    · simp [same,ih]

end LinkBuckets
