import LinkObjects

/-! Names that only one of the two linkers defines. GNU ld wants a startup file for `__dso_handle`. LLD has no `__etext`,
no start of the TLS data and no name for the unwind table. `link_reference_modes.py` tries all names with both linkers. -/
namespace LinkReference
open LinkObjects

private def spelled (s : String) (ok : let xs := LinkReserved.ascii s
    xs ≠ [] ∧ 0 ∉ xs ∧ ∀ x ∈ xs, x < 256 := by decide) : SymbolName := ⟨LinkReserved.ascii s,ok.1,ok.2.1,ok.2.2⟩

/-- The linker of this mode leaves these names undefined. A weak use of one gets zero, and a strong one is an error.
Without a mode, the reference defines them all. -/
def lacking : Option Flavor → List SymbolName
  | some .gnu => [spelled "__dso_handle"]
  | some .lld => [spelled "__etext",spelled "__tdata_start",spelled "__GNU_EH_FRAME_HDR"]
  | none => []

theorem lacking_reserved {f : Option Flavor} {n : SymbolName} (mem : n ∈ lacking f) : n.bytes.head? = some 95 := by
  have all : ∀ f, ∀ n ∈ lacking f, n.bytes.head? = some 95 := by
    intro f
    rcases f with _ | f
    · decide
    · cases f <;> decide
  exact all f n mem

end LinkReference
