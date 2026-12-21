import LinkSelectionState

/-! Start with the regular objects. After each extraction publish all
definitions of that member before searching for the next one. -/
open Aeneas Aeneas.Std Result LinkResolve
open bald_resolve_lazy_table Relr.Dynamic.Archive.Extracted
namespace LinkReference.Selection
set_option maxHeartbeats 2000000

abbrev Table := Nat → Definition
def empty : Table := fun _ => .None
def settled (t : Table) (d : Demand) := covers (byte (t d.ref.key)) d.upgrade

def insert (t : Table) : List Defn → Result Table
  | [] => ok t
  | x :: xs => do
    let v ← publish (t x.key) (strength x)
    insert (fun k => if k = x.key then v else t k) xs

private theorem atKey (t : Table) (x : Defn) (v : Definition)
    (value : byte v = max (byte (t x.key)) (byte (strength x))) (d : Demand) :
    settled (fun k => if k = x.key then v else t k) d =
      (settled t d || answers d x) := by
  rw [answers_iff]
  by_cases eq : x.key = d.ref.key
  · simp [settled,value,eq,covers]
  · simp [settled,eq,Ne.symm eq]

theorem inserted (t : Table) (xs : List Defn) :
    ∃ u, insert t xs = ok u ∧ ∀ d, settled u d = (settled t d || xs.any (answers d)) := by
  induction xs generalizing t with
  | nil => exact ⟨t,rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨v,run,value⟩ := published (t x.key) (strength x)
    obtain ⟨u,more,good⟩ := ih (fun k => if k = x.key then v else t k)
    refine ⟨u,?_,?_⟩
    · rw [insert,run,bind_ok,more]
    intro d
    rw [good,atKey t x v value,List.any_cons,Bool.or_assoc]

def Represents (t : Table) (live : List Object) :=
  ∀ d, settled t d = live.any (fun o => o.defs.any (answers d))

theorem initial (live : List Object) :
    ∃ t, insert empty (live.flatMap Object.defs) = ok t ∧ Represents t live := by
  obtain ⟨t,run,good⟩ := inserted empty (live.flatMap Object.defs)
  refine ⟨t,run,fun d => ?_⟩
  rw [good]
  have none : settled empty d = false := by
    cases h : d.upgrade <;> simp [settled,empty,byte,Discriminant.read_discriminant,
      Definition.read_discriminant,covers,h]
  simp [none,List.any_flatMap]

theorem extend {t : Table} {live : List Object} (rep : Represents t live) (o : Object) :
    ∃ u, insert t o.defs = ok u ∧ Represents u (live ++ [o]) := by
  obtain ⟨u,run,good⟩ := inserted t o.defs
  exact ⟨u,run,fun d => by simp [good,rep d]⟩

end LinkReference.Selection
