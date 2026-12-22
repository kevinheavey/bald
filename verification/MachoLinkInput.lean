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
  then holds an address in the object file. -/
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
  align : Nat
  /-- In the object file, where symbol values also count from. -/
  address : Nat
  size : Nat
  /-- Empty for zero-filled sections, otherwise `size` bytes. -/
  data : ByteArray
  fixups : Array Fixup
  reserved1 : Nat
  reserved2 : Nat
  deriving Inhabited

inductive Location where
  | undefined
  | absolute
  /-- Tentative storage. -/
  | common (size align : Nat)
  | inside (index : Nat)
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
  deriving Inhabited

structure LibraryExport where
  name : String
  weak : Bool
  threadLocal : Bool
  deriving DecidableEq, Repr, Inhabited

/-- A dylib, or a `.tbd` file that describes one. -/
structure Library where
  path : String
  installName : String
  current : Nat
  compatibility : Nat
  platforms : List Platform
  exports : Array LibraryExport
  /-- Install names of the libraries whose exports it passes on. -/
  reexports : List String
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
