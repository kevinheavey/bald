import CoreLink

/-! What a Mach-O object or library says, as the linker sees it. Only
64-bit little-endian files are covered. -/
namespace MachoLink
open CoreLink

inductive Arch where
  | x64 | arm64 | arm64e
  deriving DecidableEq, Repr, Inhabited

inductive Target where
  /-- A position in `ObjectFile.symbols`. -/
  | symbol (index : Nat)
  /-- A position in `ObjectFile.sections`, counted from zero. The field
  then holds an address in the object file, or the distance to one if the
  relocation is PC-relative. -/
  | section_ (index : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- One relocation after its paired record is folded in: ADDEND gives
the addend, and SUBTRACTOR gives `minus`. -/
structure FixupKind where
  /-- X86_64_RELOC_* or ARM64_RELOC_*. -/
  code : Nat
  /-- In bytes. -/
  width : Nat
  pcrel : Bool
  minus : Option Target
  deriving DecidableEq, Repr, Inhabited

abbrev Fixup := CoreLink.Fixup FixupKind Target

structure Section where
  segment : String
  name : String
  /-- S_* type and S_ATTR_* bits. -/
  flags : Nat
  /-- In bytes. -/
  align : Nat
  /-- In the object file, where symbol values also count from. -/
  address : Nat
  size : Nat
  /-- Empty for zero-filled sections, otherwise `size` bytes. -/
  data : ByteArray
  /-- In file order. A pointer that only the indirect symbol table names
  comes last, as an UNSIGNED fixup. -/
  fixups : Array Fixup
  reserved1 : Nat
  reserved2 : Nat
  deriving Inhabited

inductive Location where
  | undefined
  | absolute
  /-- Tentative storage. The alignment is in bytes, or zero if the file
  leaves it to the linker. -/
  | common (size align : Nat)
  | inside (index : Nat)
  /-- Another name for a symbol, which any file may define. -/
  | alias (name : String)
  deriving DecidableEq, Repr, Inhabited

structure Symbol where
  name : String
  location : Location
  /-- As stored: an address in the object file for `inside`. -/
  value : Nat
  /-- N_EXT. -/
  external : Bool
  /-- N_PEXT, which hides the symbol from other images. -/
  hidden : Bool
  /-- N_WEAK_REF, N_WEAK_DEF, N_ALT_ENTRY and the rest. -/
  desc : Nat
  deriving Repr, Inhabited

/-- The smallest part of a section that the linker keeps, drops or moves.
`MachoLinkReadAtoms` divides a file into these. -/
structure Atom where
  /-- A position in `ObjectFile.sections`. -/
  section_ : Nat
  /-- From the start of the section. The output address must have the same
  remainder modulo the section's alignment. -/
  start : Nat
  size : Nat
  /-- Positions in `ObjectFile.symbols` of the names inside it. Only the
  last atom of a section has names at its end. -/
  symbols : Array Nat
  /-- With offsets from the start of the atom. -/
  fixups : Array Fixup
  deriving Inhabited

/-- LC_BUILD_VERSION, or the older command for one platform. Versions
are packed as in the file. -/
structure Platform where
  /-- PLATFORM_*. -/
  id : Nat
  minimum : Nat
  sdk : Nat
  deriving DecidableEq, Repr, Inhabited

structure DataInCode where
  /-- An address in the object file, like a symbol's value. -/
  address : Nat
  length : Nat
  kind : Nat
  deriving DecidableEq, Repr, Inhabited

/-- What `__eh_frame` says about one function. -/
structure FrameRecord where
  /-- A position in `ObjectFile.sections`, and where the record starts there. -/
  section_ : Nat
  start : Nat
  /-- These are positions in `ObjectFile.symbols`. -/
  function : Nat
  personality : Option Nat
  lsda : Option Nat
  /-- Bytes of code. -/
  length : Nat
  /-- The instructions of the CIE, then those of the function. -/
  program : ByteArray
  deriving Inhabited

structure ObjectFile where
  path : String
  arch : Arch
  platforms : List Platform
  sections : Array Section
  /-- Without debugging stabs. The reader renumbers every reference. -/
  symbols : Array Symbol
  /-- MH_SUBSECTIONS_VIA_SYMBOLS: symbols divide sections into atoms. -/
  atoms : Bool
  /-- Each LC_LINKER_OPTION, as the arguments it adds. -/
  options : List (List String)
  dataInCode : Array DataInCode
  /-- LC_LINKER_OPTIMIZATION_HINT: the kind (LOH_ARM64_*) and the addresses of arm64 instructions that
  make one address together. The registers in between are used for nothing else. -/
  hints : Array (Nat × List Nat) := #[]
  /-- The reader leaves this empty. `ObjectFile.explicit` fills it in. -/
  frames : Array FrameRecord := #[]
  /-- Functions that choose what a name stands for when the program runs, as
  positions in `symbols` of the name and of the function. `ObjectFile.expand` fills this in. -/
  resolvers : Array (Nat × Nat) := #[]
  deriving Inhabited

structure LibraryExport where
  /-- As found, so `$ld$` names still need to be interpreted. -/
  name : String
  /-- A weak definition. -/
  weak : Bool
  threadLocal : Bool
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- A dylib, or one document of a `.tbd` file, which describes one. -/
structure Library where
  path : String
  installName : String
  current : Nat
  compatibility : Nat
  platforms : List Platform
  exports : Array LibraryExport
  /-- Install names of the libraries whose exports it passes on. -/
  reexports : List String
  /-- Where `@rpath` in `reexports` may lead. -/
  runpaths : List String
  /-- If not empty, only these may link to it directly. -/
  clients : List String
  /-- The framework it is part of, whose other parts may link to it. -/
  umbrella : Option String
  /-- MH_DEAD_STRIPPABLE_DYLIB: not loaded if nothing refers to it. -/
  deadStrippable : Bool
  deriving Repr, Inhabited

/-- How an image refers to a dylib. -/
inductive Loading where
  | regular | weak | reexport | lazy | upward
  deriving DecidableEq, Repr, Inhabited

inductive Input where
  | object (file : ObjectFile)
  | library (file : Library) (loading : Loading)
  /-- `whole` is -force_load. -/
  | archive (path : String) (members : Array ObjectFile) (whole : Bool)
  deriving Inhabited

end MachoLink
