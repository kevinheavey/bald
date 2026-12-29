import PeLinkStages

/-! When an export table is the one that the command asks for (`Exported` in PeLinkStages), in terms of the rows that a linker plans.
See clanker-docs/pe-link-claim.md.

A `Row` is one export of the plan, with a name, a number and what it leads to. `Row.Answers` says that it is what some `Ask` wants. Bald's
planner is proved to return such rows, and its writer to store them, so the two meet in `exported_rows`. -/
namespace PeLink.Meaning
open CoreLink

/-- One export that a linker plans. -/
structure Row where
  name : String
  /-- The DLL exports only the number. -/
  nameless : Bool
  ordinal : Nat
  /-- A name in another DLL, or a symbol. -/
  target : String ⊕ String
  deriving DecidableEq, Repr

/-- What the loader finds for a row, if `place` gives the addresses of symbols. -/
def Row.shown (place : String → Nat) (r : Row) : Export :=
  ⟨r.ordinal,if r.nameless then [] else [r.name],match r.target with
    | .inl t => .forward t
    | .inr s => .address (place s)⟩

/-- A row is what `a` asks for. -/
structure Row.Answers (r : Row) (a : Ask) : Prop where
  name : a.nameless = true ∨ r.nameless = false ∧ a.name = r.name
  nameless : r.nameless = true → a.nameless = true
  ordinal : a.ordinal.all (· == r.ordinal) = true
  target : match r.target with
    | .inl t => a.target = .inl (.forward t)
    | .inr s => a.target = .inr s

/-- **The rows are the ones that the command asks for.** -/
structure Planned (l : Link) (rows : List Row) : Prop where
  all : ∀ a ∈ l.asked, ∃ r ∈ rows, r.Answers a
  only : ∀ r ∈ rows, ∃ a ∈ l.asked, r.Answers a ∧ (r.nameless = false → a.name = r.name)

/-- The addresses of the symbols that rows lead to are those of the definitions. -/
def Reached (l : Link) (im : Image) (rows : List Row) (place : String → Nat) : Prop :=
  ∀ r ∈ rows, ∀ s, r.target = .inr s → ∃ t offset, l.named s = .ok (.place t offset) ∧ im.reach t offset = some (place s)

theorem Row.Answers.serves {l : Link} {im : Image} {rows : List Row} {place : String → Nat} {r : Row} {a : Ask}
    (h : r.Answers a) (mem : r ∈ rows) (reached : Reached l im rows place) : l.Serves im (r.shown place) a := by
  have name : a.nameless = true ∨ a.name ∈ (r.shown place).names := by
    rcases h.name with h | ⟨named,same⟩
    · exact .inl h
    · exact .inr (by simp [shown,named,same])
  refine ⟨name,h.ordinal,?_⟩
  have target := h.target
  cases is : r.target with
  | inl t =>
    simp only [is] at target
    rw [target]
    simp [shown,is]
  | inr s =>
    simp only [is] at target
    obtain ⟨t,offset,named,at_⟩ := reached r mem s is
    rw [target]
    simp [shown,is,named,at_]

/-- **The export stage.** If the loader finds the planned rows, they are what was asked for, and lead where they should. -/
theorem exported_rows {l : Link} {x : Output} {im : Image} {rows : List Row} {place : String → Nat} (planned : Planned l rows)
    (reached : Reached l im rows place) (found : ∀ e, e ∈ x.view.exports.toList ↔ ∃ r ∈ rows, r.shown place = e)
    (titled : l.Titled x) : Exported l x im where
  all a mem := by
    obtain ⟨r,there,answers⟩ := planned.all a mem
    exact ⟨_,(found _).mpr ⟨r,there,rfl⟩,answers.serves there reached⟩
  only e mem := by
    obtain ⟨r,there,rfl⟩ := (found e).mp mem
    obtain ⟨a,asked,answers,named⟩ := planned.only r there
    have serves := answers.serves there reached
    refine ⟨fun none_ => ⟨a,asked,?_,serves⟩,fun n mem => ?_⟩
    · cases is : r.nameless with
      | true => exact answers.nameless is
      | false => simp [Row.shown,is] at none_
    · cases is : r.nameless with
      | true => simp [Row.shown,is] at mem
      | false =>
        simp only [Row.shown,is,Bool.false_eq_true,ite_false,List.mem_singleton] at mem
        exact ⟨a,asked,(named is).trans mem.symm,serves⟩
  titled := titled

end PeLink.Meaning
