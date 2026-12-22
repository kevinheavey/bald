import Std.Data.HashMap.Lemmas

/-! Index the first matching row without losing input order. -/
namespace LinkFirst
open Std

structure Index (κ α : Type) where
  find : κ → Option α

variable {κ α : Type} [BEq κ] [Hashable κ]

def build (key : α → κ) (xs : List α) : Index κ α :=
  let t := xs.foldr (fun x (m : HashMap κ α) => m.insert (key x) x) {}
  ⟨fun k => t[k]?⟩

theorem exact [LawfulBEq κ] (key : α → κ) (xs : List α) (k : κ) :
    (build key xs).find k = xs.find? (fun x => key x == k) := by
  unfold build
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons,HashMap.getElem?_insert,List.find?_cons]
    cases key x == k <;> simp <;> exact ih

/-- Index the first file containing each key even when several rows
of one file or rows from several files carry that key. -/
def owners {β : Type} (rows : α → List β) (key : β → κ) (files : List α) : Index κ α :=
  let table := build Prod.fst (files.flatMap fun x => (rows x).map fun y => (key y,x))
  ⟨fun k => (table.find k).map Prod.snd⟩

theorem owners_exact [LawfulBEq κ] {β : Type} (rows : α → List β) (key : β → κ)
    (files : List α) (k : κ) :
    (owners rows key files).find k = files.find? (fun x => (rows x).any fun y => key y == k) := by
  simp only [owners,exact]
  induction files with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.find?_append,List.find?_map,Function.comp_def,List.find?_cons]
    cases h : (rows x).find? (fun y => key y == k) with
    | none =>
      have miss := List.find?_eq_none.mp h
      have absent : (rows x).any (fun y => key y == k) = false := by
        simpa [List.any_eq_true] using miss
      simp only [absent,Option.map_none]
      exact ih
    | some y =>
      have present : (rows x).any (fun z => key z == k) = true :=
        List.any_eq_true.mpr ⟨y,List.mem_of_find?_eq_some h,(List.find?_some (p := fun z => key z == k) h)⟩
      simp [present]

end LinkFirst
