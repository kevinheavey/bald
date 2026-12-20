import CliChoice

/-! A selector can be a separate option with a missing value, a separate
option with a value or an eligible joined spelling. CPU switches take
precedence over a joined spelling in GNU syntax. -/
namespace CliChoice
open CliDriver

structure Names (α : Type) where
  separate : α
  joined : α → Option α
  cpu : α → Bool

variable {α : Type} [DecidableEq α]

def raw (names : Names α) (g : Grammar) (head : α) (values : List α) : Option (Option α) :=
  if head = names.separate then some values.head?
  else if elfSyntax g || (!llvm g && names.cpu head) then none
  else (names.joined head).map some

def propose (names : Names α) (pe : α → Bool) (fallback : Bool) (g : Grammar)
    (head : α) (values : List α) : Option (Offer α) :=
  (raw names g head values).map fun value => ⟨(value.map pe).getD fallback, value⟩

theorem missing (names : Names α) (pe : α → Bool) (fallback : Bool) (g : Grammar) :
    propose names pe fallback g names.separate [] = some ⟨fallback, none⟩ := by
  simp [propose, raw]

theorem separate (names : Names α) (pe : α → Bool) (fallback : Bool) (g : Grammar)
    (x : α) (xs : List α) :
    propose names pe fallback g names.separate (x :: xs) = some ⟨pe x, some x⟩ := by
  simp [propose, raw]

theorem no_joined (names : Names α) (g : Grammar) (head : α) (values : List α)
    (other : head ≠ names.separate) (elf : elfSyntax g) :
    raw names g head values = none := by simp [raw, other, elf]

theorem skip_cpu (names : Names α) (g : Grammar) (head : α) (values : List α)
    (other : head ≠ names.separate) (gnu : llvm g = false) (hint : names.cpu head) :
    raw names g head values = none := by simp [raw, other, gnu, hint]

end CliChoice
