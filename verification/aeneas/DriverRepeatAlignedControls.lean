import DriverRepeatAligned
import DriverRepeatOffersRows

/-! The two rows come from the checked provider table. Perturbations
that the offer projection cannot see must still change the full list. -/
namespace LinkReference.Equivalence.DriverRepeatAligned.Controls
open DriverRepeatOffers

private def nullRow : Relr.Elf.Objects.Symbol := ⟨[],0,0,0,0,0⟩
private def definition : Relr.Elf.Objects.Symbol := ⟨[102],1,16,0,0,0⟩
private def rows : Table (List Relr.Elf.Objects.Symbol) Relr.Elf.Objects.Symbol := ⟨id,fun _ _ z => z⟩
private def good := [nullRow,definition]

theorem accept : rows.Reads good LinkShared.info₂ := by
  have eq : LinkShared.info₂.symbols.toList = good := provider LinkShared.read₂.1
  constructor
  · rw [← Array.length_toList,eq]; rfl
  · intro j x z here there
    rw [← Array.getElem?_toList,eq] at there
    exact Option.some.inj (here.symm.trans there)

private def summary (xs : List Relr.Elf.Objects.Symbol) :=
  offers (table ⟨#[],0,xs.toArray⟩)

theorem reject :
    let changedNull := [{nullRow with other := 4},definition]
    let changedSize := [nullRow,{definition with size := 1}]
    summary changedNull = summary good ∧ summary changedSize = summary good ∧
    rows.project changedNull ≠ rows.project good ∧
    rows.project changedSize ≠ rows.project good ∧
    rows.project good.reverse ≠ rows.project good ∧
    rows.project (good ++ [nullRow]) ≠ rows.project good := by
  refine ⟨rfl,rfl,?_,?_,?_,?_⟩
  · intro eq
    exact absurd (congrArg (List.map SystemLink.InputSymbol.other) eq) (by decide +kernel)
  · intro eq
    exact absurd (congrArg (List.map SystemLink.InputSymbol.size) eq) (by decide +kernel)
  · intro eq
    exact absurd (congrArg (List.map SystemLink.InputSymbol.binding) eq) (by decide +kernel)
  · intro eq
    exact absurd (congrArg List.length eq) (by decide +kernel)

#print axioms accept
#print axioms reject
end LinkReference.Equivalence.DriverRepeatAligned.Controls
