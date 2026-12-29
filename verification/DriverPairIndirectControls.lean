import DriverPairIndirect

/-! Distinguish missing sections, missing rows and a routed relocation.
The two good rows deliberately have different addresses. -/
namespace LinkReference.Equivalence.DriverPairIndirect.Controls
open DriverImageResolvers

def rows : Rows
  | 1 => some (4096,16)
  | 2 => some (8192,8)
  | 3 => some (12288,24)
  | _ => none

def routed : Option Sections := some ⟨1,2,none⟩
def localTable : Option Sections := some ⟨1,2,some 3⟩

theorem routedWords :
    bounds rows (routed.map Sections.rela) = some (0,0) ∧
    routed.map Sections.rela ≠ none ∧
    address rows (routed.map Sections.igot) ≠ some 0 ∧
    address rows (routed.map Sections.iplt) ≠ address rows (routed.map Sections.igot) := by
  decide

theorem localWords :
    bounds rows (localTable.map Sections.rela) = some (12288,12312) ∧
    address rows (localTable.map Sections.igot) = some 8192 ∧
    address rows (localTable.map Sections.iplt) = some 4096 := by
  decide

theorem missing :
    address rows (some 4) = none ∧ address rows none = some 0 ∧
    bounds rows (some (some 4)) = none := by
  decide

#print axioms routedWords
#print axioms localWords
#print axioms missing
end LinkReference.Equivalence.DriverPairIndirect.Controls
