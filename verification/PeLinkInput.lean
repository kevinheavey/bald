import CoreLink
import PeLinkMachine

/-! What a COFF object or import library member says, as the linker sees
it. Readers produce these values. Numbers keep their COFF meaning, and
flags the linker does not know are kept as found. -/
namespace PeLink
open CoreLink

/-- `kind` is IMAGE_REL_*, whose meaning depends on the machine. `target`
is a position in `ObjectFile.symbols`. IMAGE_REL_*_PAIR records are
folded into the relocation before them, as its addend. -/
abbrev Fixup := CoreLink.Fixup Nat Nat

/-- IMAGE_COMDAT_SELECT_*. -/
inductive Selection where
  | noDuplicates | any | sameSize | exactMatch | largest | newest
  /-- Kept exactly when this section of the same file is kept. -/
  | associative (index : Nat)
  deriving DecidableEq, Repr, Inhabited

structure Comdat where
  selection : Selection
  /-- The symbol whose name identifies the group. Associative sections
  have none, nor do the `.xdata$` and `.pdata$` sections that GCC writes. -/
  leader : Option Nat
  /-- The size before the assembler rounded it up, as GNU as does. -/
  length : Nat
  checksum : Nat
  deriving Repr, Inhabited

structure Section where
  /-- The full name, with its `$` suffix. -/
  name : String
  /-- IMAGE_SCN_*, without the alignment bits. -/
  flags : Nat
  /-- Absent when the header names none. LLD then uses 16 and GNU ld 4 on
  i386, which decides whether pieces of `.idata` and `.CRT` stay adjacent. -/
  align : Option Nat
  /-- In memory. Exceeds `data.size` only for data the file does not store. -/
  size : Nat
  data : ByteArray
  fixups : Array Fixup
  /-- Absent from some sections flagged IMAGE_SCN_LNK_COMDAT, since GCC
  writes `.pdata$` and `.eh_frame$` ones that no symbol describes. -/
  comdat : Option Comdat
  deriving Inhabited

/-- Whether a field of four bytes at `offset` is the distance of a direct call or jump on x64 or i386. -/
def Section.calls (s : Section) (offset : Nat) : Bool :=
  s.flags &&& 0x20000000 != 0 && offset != 0 && (s.data[offset-1]?).any [0xe8,0xe9].contains

inductive Location where
  | undefined
  | absolute
  /-- Tentative storage. The symbol's value is its size. -/
  | common
  | debug
  /-- A position in `ObjectFile.sections`, counted from zero. -/
  | inside (index : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- A weak external, which falls back to another symbol. -/
structure Weak where
  /-- Position of the fallback in `ObjectFile.symbols`. -/
  fallback : Nat
  /-- IMAGE_WEAK_EXTERN_*. -/
  search : Nat
  deriving DecidableEq, Repr, Inhabited

structure Symbol where
  name : String
  location : Location
  value : Nat
  /-- IMAGE_SYM_CLASS_*. -/
  storage : Nat
  /-- IMAGE_SYM_DTYPE_FUNCTION in the type field. -/
  function : Bool
  weak : Option Weak
  deriving Repr, Inhabited

/-- `A=B`, at the first equals sign. -/
def equation (value : String) : Option (String × String) :=
  match value.toList.span (· != '=') with
  | (c::a,_::d::b) => some (String.ofList (c::a),String.ofList (d::b))
  | _ => none

structure ObjectFile where
  path : String
  /-- Absent in an object that suits every machine. -/
  machine : Option Machine
  /-- Those with headers, in order, then an empty one for each symbol that
  declares a section, as Microsoft's import libraries do. -/
  sections : Array Section
  /-- Without auxiliary rows. The reader renumbers every reference. -/
  symbols : Array Symbol
  /-- The text of each `.drectve` section. -/
  directives : List String
  /-- The value of `@feat.00`, zero when absent. -/
  features : Nat
  /-- The functions that `.sxdata` lists as exception handlers, by position in
  `symbols`. Only i386 has them. -/
  handlers : Array Nat
  deriving Inhabited

/-- Which of several fallbacks of one name counts. The linkers differ. -/
inductive WeakRule where
  /-- GNU ld takes the first. -/
  | first
  /-- LLD does the same with MinGW, but one that defines something replaces a null one. -/
  | defined
  /-- For `lld-link` they have to be the same symbol. -/
  | single
  /-- So they do for Microsoft's linker, if both files ask for an alias. It takes one over a dependency that is not one. -/
  | alias
  deriving DecidableEq, Repr, Inhabited

/-- How the loader finds an imported symbol in its DLL. -/
inductive ImportName where
  | ordinal (n : Nat)
  | named (name : String) (hint : Nat)
  deriving DecidableEq, Repr, Inhabited

inductive ImportKind where
  | code | data | const
  deriving DecidableEq, Repr, Inhabited

/-- One short import record from an import library. -/
structure ImportFile where
  path : String
  machine : Machine
  library : String
  /-- The name that objects use, before any `__imp_` prefix. -/
  symbol : String
  kind : ImportKind
  /-- What the DLL exports, after applying the record's name type. -/
  source : ImportName
  deriving Repr, Inhabited

inductive Input where
  | object (file : ObjectFile)
  | import (file : ImportFile)
  /-- `whole` is /wholearchive. `sorted` says that the library has the second
  symbol index of Microsoft's format, which is in the order of the names. -/
  | archive (path : String) (members : Array Input) (whole : Bool) (sorted : Bool := false)
  /-- An archive member that is neither an object nor an import record. The
  link fails with the reason if it needs the member. -/
  | other (path : String) (reason : String)
  deriving Inhabited

end PeLink
