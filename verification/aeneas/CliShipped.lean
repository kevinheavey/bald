import CliIndexLongest
import CliElfTable
import CliMachoTable
import CliCoffTable
import CliMingwTable
import CliGnuTable
import CliArity.Funs

/-! The five concrete Rust arrays, with all roots and row certificates
checked. The combined vocabulary stores ELF, Mach-O and MinGW in bits
zero, one and two respectively. -/
open Aeneas Aeneas.Std Result CliTrie CliIndex
open core.iter.traits.iterator IteratorStream
namespace CliShipped

inductive Index where
  | elf | macho | coff | mingw | gnu
  deriving DecidableEq

namespace Index

def table : Index → Slice Node
  | .elf => ELF
  | .macho => MACHO
  | .coff => COFF
  | .mingw => MINGW
  | .gnu => GNU

def names : Index → Names
  | .elf => Declared.ELF.names
  | .macho => Declared.MACHO.names
  | .coff => Declared.COFF.names
  | .mingw => Declared.MINGW.names
  | .gnu => Declared.GNU.names

theorem checked (t : Index) : ∃ count, Checked t.names count t.table := by
  cases t
  · exact ⟨_,Declared.ELF.checked⟩
  · exact ⟨_,Declared.MACHO.checked⟩
  · exact ⟨_,Declared.COFF.checked⟩
  · exact ⟨_,Declared.MINGW.checked⟩
  · exact ⟨_,Declared.GNU.checked⟩

theorem nonempty (t : Index) : t.table.val ≠ [] := (t.checked.choose_spec).populated

def catalogue (t : Index) : CliWidths.Catalogue := ⟨t.table, t.nonempty⟩

theorem exactName (t : Index) {I : Type} (it : Iterator I Std.U8)
    {iter : I} {w} (read : Reads it.next iter w) (count : Std.Usize) (mask : Std.U8) :
    bald_driver_options_trie.exact it t.table iter (decide (t = .coff)) = ok (some (count,mask)) ↔
      ∃ f, declares t.names t.table.val.length (decide (t = .coff)) w f ∧ terminal f count mask := by
  obtain ⟨n,ns,root⟩ := List.exists_cons_of_ne_nil t.nonempty
  exact Valid.exactName _ t.checked.choose_spec.valid it _ root read count mask

theorem lookup (t : Index) (s : Str) :
    ∃ m, bald_driver_options_trie.lookup t.table s (decide (t = .coff)) = ok m ∧
      ∀ k, ∃ answer, records m k answer ∧
        Winner (offered t.names t.table.val.length (decide (t = .coff)) (doubleDash s)
          k (Slice.val s)) answer := by
  obtain ⟨n,ns,root⟩ := List.exists_cons_of_ne_nil t.nonempty
  exact Valid.lookup _ t.checked.choose_spec.valid _ root s

end Index

/-- A single instance for specialization of the generic driver proofs. -/
inductive Release where
  | current

@[instance_reducible] def released : CliWidths.Tables Release where
  elf := Index.elf.catalogue
  macho := Index.macho.catalogue
  coff := Index.coff.catalogue
  mingw := Index.mingw.catalogue
  combined := Index.gnu.catalogue

end CliShipped
