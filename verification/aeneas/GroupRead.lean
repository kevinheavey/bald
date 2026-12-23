import GroupWords
import ParseIndexed

/-! One section group: the parser keeps the members, the flag and the hash of
the signature that the reference reads. -/
open Aeneas Aeneas.Std Result ParseRun LinkBytes
namespace bald_input_parse
open Stub (field unsigned)
open Relr.Elf (number)
open Relr.Elf.Objects (FileInfo Section Symbol)
open bald_elf_abi (Shdr Sym)
open bald_input_facts.member (GsymMeta)
open bald_input_parse_groups
variable {σ : Type} [Foreign σ] [Calls σ]

/-- A word of a group, as the reference reads it. -/
theorem Words.word {d : Slice Std.U8} {x : Shdr} {w : Slice Std.U32} (h : Words d x w) {i : Nat} {v}
    (here : w.val[i]? = some v) : v.val = number (bytes d.val) (x.sh_offset.val + 4*i) 4 := by
  have lt := (List.getElem?_eq_some_iff.mp here).1
  have fits := h.2.fits
  rw [h.2.row i v here,← LinkFields.number_unsigned _ _ _ (by omega),Nat.mul_comm]

/-- The words after the first are the members. -/
theorem Words.members {d : Slice Std.U8} {x : Shdr} {w : Slice Std.U32} (h : Words d x w) :
    (w.val.drop 1).map (·.val) =
      (List.range (x.sh_size.val/4 - 1)).map fun j => number (bytes d.val) (x.sh_offset.val+4+j*4) 4 := by
  apply List.ext_getElem
  · simp [h.1]
  · intro i a b
    simp only [List.length_map,List.length_drop] at a
    simp only [List.getElem_map,List.getElem_drop,List.getElem_range]
    rw [h.word (List.getElem?_eq_getElem (by omega))]
    congr 1
    omega

end bald_input_parse
