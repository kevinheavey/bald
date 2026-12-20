import CliArity.Funs
import CliTriePolicy

/-! Match the translated driver lookups against the same five packed
tables. Only COFF folds case. Other LLVM drivers select their own trie,
while the four remaining drivers share the combined GNU table. -/
open Aeneas Aeneas.Std Result CliTrie CliText
open core.str.iter core.iter.traits.iterator
namespace CliWidths

attribute [local implicit_reducible] Str
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

namespace Catalogue

def first (t : Catalogue) : Node := t.nodes.val.head t.populated

theorem root (t : Catalogue) : t.nodes.val = t.first :: t.nodes.val.tail :=
  (List.cons_head_tail t.populated).symm

def entry (t : Catalogue) (coff : Bool) (xs : List Std.U8) : Option (Std.Usize × Std.U8) :=
  fullName t.nodes.val coff 0 t.first xs

theorem find (t : Catalogue) (coff : Bool) (w : Str) :
    bald_driver_options_trie.exact IteratorBytes t.nodes ⟨bytes w⟩ coff = ok (t.entry coff (bytes w)) :=
  complete IteratorBytes t.nodes coff t.root (readBytes (bytes w))

theorem dashed (t : Catalogue) (w : Str) :
    bald_driver_options_trie.exact (IteratorChain (IteratorOnce Std.U8) IteratorBytes)
      t.nodes ⟨some ⟨some 45#u8⟩,⟨bytes w⟩⟩ false = ok (t.entry false (45#u8 :: bytes w)) :=
  complete _ t.nodes false t.root (prepend (bytes w))

def choice (t : Catalogue) (coff : Bool) (w : Str) (k : Nat) : Option Bool :=
  best t.nodes.val coff (doubleDash w) k 0 t.first 0 (bytes w)

def accepts (t : Catalogue) (coff : Bool) (w : Str) : Bool :=
  (List.range 8).any fun k => (t.choice coff w k).isSome

def short (t : Catalogue) (coff : Bool) (w : Str) : Bool :=
  (List.range 8).any fun k => (t.choice coff w k).getD false

theorem flags (t : Catalogue) (coff : Bool) (w : Str) :
    ∃ a b, bald_driver_options_trie.lookup t.nodes w coff = ok (a,b) ∧
      decide (a.val ≠ 0) = t.accepts coff w ∧ decide (b.val ≠ 0) = t.short coff w := by
  obtain ⟨⟨a,b⟩, lookup, hits⟩ := recognize t.nodes w coff t.root
  refine ⟨a,b,lookup,?_⟩
  rw [anyBit, anyBit]
  constructor
  · exact congrArg (List.any (List.range 8)) (funext fun k => (hits k).1)
  · exact congrArg (List.any (List.range 8)) (funext fun k => (hits k).2)

end Catalogue

variable {σ : Type} [Tables σ]

def Tables.map : Driver → Catalogue
  | .Elf => Tables.elf
  | .Macho => Tables.macho
  | .Coff => Tables.coff
  | .Mingw => Tables.mingw
  | _ => Tables.combined

def folded : Driver → Bool
  | .Coff => true
  | _ => false

def Tables.exact (d : Driver) (w : Str) := (Tables.map d).entry (folded d) (bytes w)

theorem exactEntry (d : Driver) (w : Str) : scan.table_exact d w = ok (Tables.exact d w) := by
  cases d <;> simp [scan.table_exact, Tables.exact, Tables.map, Driver.llvm, Driver.schema, folded,
    ELF, MACHO, MINGW, COFF, GNU, Driver.Insts.CoreCmpPartialEqDriver.eq, Discriminant.read_discriminant,
    Driver.read_discriminant, core.str.Str.bytes, Catalogue.find]

theorem matchSchema (d : Driver) (w : Str) (llvm : d.llvm = ok true) :
    matched d w = ok (if (Tables.map d).accepts (folded d) w then
      some (Matched.mk ((Tables.map d).short (folded d) w)) else none) := by
  have schema : d.schema = ok (Tables.map d).nodes := by
    cases d <;> simp_all [Driver.llvm, Driver.schema, Tables.map, ELF, MACHO, COFF, MINGW]
  have fold : Driver.Insts.CoreCmpPartialEqDriver.eq d .Coff = ok (folded d) := by
    cases d <;> simp [Driver.Insts.CoreCmpPartialEqDriver.eq, Discriminant.read_discriminant,
      Driver.read_discriminant, folded]
  obtain ⟨a,b,result,one,two⟩ := (Tables.map d).flags (folded d) w
  have short : (b != 0#u8) = !decide (b.val = 0) := by
    apply Bool.eq_iff_iff.mpr
    simp
  simp [matched, schema, fold, result, ← one, ← two, short]

end CliWidths
