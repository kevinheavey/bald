module
public import CliArity.Types
public import CliScan
public import CliTrie
public import CliGnu.Funs
public import CliWords
@[expose] public section

/-! Use the translated trie, sorted tables and shared spelling rules.
The large per-driver trie arrays and the count following a successful
PE abbreviation remain inputs. -/
open Aeneas Aeneas.Std Result

namespace CliWidths

/-- Every generated table contains a root at index zero. -/
structure Catalogue where
  nodes : Slice (Std.U16 × Std.U16 × Std.U8 × Std.U8 × Std.U8 × Std.U8)
  populated : nodes.val ≠ []

class Tables (model : outParam Type) extends CliGnu.Expansion model where
  elf : Catalogue
  macho : Catalogue
  coff : Catalogue
  mingw : Catalogue
  combined : Catalogue
  abbreviated : Str → Option Str → Option Std.Usize

variable {σ : Type} [Tables σ]

def ELF := ok Tables.elf.nodes
def MACHO := ok Tables.macho.nodes
def COFF := ok Tables.coff.nodes
def MINGW := ok Tables.mingw.nodes
def GNU := ok Tables.combined.nodes

def bald_args_spelling.scan.joined_emulation :=
  bald_driver_options.bald_args_spelling.scan.joined_emulation

def bald_args_spelling.known_gnu_long_option := CliGnu.known_gnu_long_option
def bald_args_spelling.scan.gnu_operands := CliGnu.scan.gnu_operands
def bald_args_spelling.scan.before_equals := CliGnu.scan.before_equals
def bald_args_spelling.scan.gnu_expansion := CliGnu.scan.gnu_expansion
def scan.pe_abbreviation (s : Str) (next : Option Str) := ok (Tables.abbreviated s next)

end CliWidths
