import FileRows
import LinkFields
import RelaTable

/-! What the claim about whole links reads from a table of relocations that Bald wrote. -/
open Aeneas Aeneas.Std
open LinkBytes (bytes)
namespace LoaderRead
open RelaTable

/-- **The claim reads relocation `k` as it was meant**: its place, its type, the row of its symbol and its addend. -/
theorem reads {old new : List Std.U8} {p : Nat} {rs : List Row} (held : Holds old new p rs) (room : p+24*rs.length ≤ old.length) {k : Nat} {r : Row} (at_ : rs[k]? = some r) (kind : 0 < r.kind ∧ r.kind < 2^32) :
    FileRows.row (bytes new) (p+24*k) = some ⟨r.site,r.kind,r.symbol,r.addend⟩ := by
  obtain ⟨site,info,addend⟩ := held.row k r at_
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  have long := held.long
  have number (q : Nat) (small : q+8 ≤ p+24*rs.length) : Relr.Elf.number (bytes new) q 8 = word new q := LinkFields.number_unsigned _ _ _ (by omega)
  rw [FileRows.row,number _ (by omega),number _ (by omega),number _ (by omega),site,info,addend]
  have type : (r.symbol*2^32+r.kind)%2^32 = r.kind := by omega
  have some_ : (r.kind == 0) = false := by simpa using Nat.pos_iff_ne_zero.mp kind.1
  simp only [type,some_,Bool.false_eq_true,ite_false]
  rw [show (r.symbol*2^32+r.kind)/2^32 = r.symbol by omega]

#print axioms reads
end LoaderRead
