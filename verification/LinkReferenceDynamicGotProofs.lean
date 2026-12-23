import LinkReferenceDynamic
import DynTlsElf
import DynSearch

/-! The PC-relative displacement names a single GLOB_DAT word for
each referenced dynamic row. Neither PLT startup mode nor subsequent
lazy demands change that address. -/
namespace LinkReference.Dynamic
open Relr.Dynamic Relr.Dynamic.PltX86 Relr.Elf

namespace Fixups

variable {x : Fixups} {a d : Access}

theorem slot (h : a ∈ x.indirect) :
    x.slots[x.slots.idxOf a.sym]? = some a.sym := by
  have mem : a.sym ∈ x.slots := List.mem_eraseDups.mpr (List.mem_map_of_mem h)
  have lt := List.idxOf_lt_length_iff.mpr mem
  exact List.getElem?_eq_some_iff.mpr ⟨lt,List.getElem_idxOf lt⟩

/-- Operand kind, destination register and caller identity do not enter
slot selection. Distinct versions with distinct symbol rows stay apart. -/
theorem sharing (m : Map) (ha : a ∈ x.indirect) (hd : d ∈ x.indirect) :
    x.target m a = x.target m d ↔ a.sym = d.sym := by
  unfold target
  constructor
  · intro eq
    have idx : x.slots.idxOf a.sym = x.slots.idxOf d.sym := by omega
    have same := slot ha
    rw [idx,slot hd] at same
    exact (Option.some.inj same).symm
  · intro eq
    rw [eq]

end Fixups

end LinkReference.Dynamic
