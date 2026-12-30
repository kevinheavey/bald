import FileRows
import LoaderIplt

/-! What the claim about whole links reads from the relocations of `LoaderIplt`. -/
open Aeneas Aeneas.Std
open LinkBytes (bytes)
open RelaTable (word)
namespace LoaderIplt

/-- **The claim reads a relocation of type `R_X86_64_IRELATIVE`** for the word of stub `k`, with the address of its resolver. -/
theorem listed {old new : List Std.U8} {p g i : Nat} {rs : List Std.U64} (rows : Rows old new p g i rs) (room : p+24*rs.length ≤ old.length) {k : Nat} {r : Std.U64} (at_ : rs[k]? = some r) :
    FileRows.row (bytes new) (p+24*k) = some ⟨g+8*(i+k),37,0,r.val⟩ := by
  obtain ⟨site,info,addend⟩ := rows.row k r at_
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  have long := rows.long
  have number (q : Nat) (small : q+8 ≤ p+24*rs.length) : Relr.Elf.number (bytes new) q 8 = word new q := LinkFields.number_unsigned _ _ _ (by omega)
  rw [FileRows.row,number _ (by omega),number _ (by omega),number _ (by omega),site,info,addend]
  rfl

#print axioms listed
end LoaderIplt
