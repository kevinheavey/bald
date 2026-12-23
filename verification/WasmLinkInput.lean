import WasmLinkModule

/-! A WebAssembly object file: a module, with the symbols and relocations
from its `linking`, `reloc.*` and `target_features` sections. -/
namespace WasmLink
open CoreLink

/-- Most relocations name a symbol. Type indices have none. -/
inductive Target where
  | symbol (index : Nat)
  | type (index : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- `kind` is R_WASM_*. -/
abbrev Fixup := CoreLink.Fixup Nat Target

inductive Definition where
  | undefined
  /-- An index in the space of the symbol's kind, counting imports. -/
  | index (n : Nat)
  /-- Part of a data segment. -/
  | data (segment offset size : Nat)
  /-- A data symbol with a fixed address. -/
  | absolute (address size : Nat)
  /-- A position in `Module.customs`. -/
  | custom (section_ : Nat)
  deriving DecidableEq, Repr, Inhabited

inductive SymbolKind where
  | func | data | global | section_ | tag | table
  deriving DecidableEq, Repr, Inhabited

structure Symbol where
  name : String
  kind : SymbolKind
  definition : Definition
  /-- For an undefined symbol other than data, the position in
  `Module.imports` of the import that stands for it. -/
  import_ : Option Nat
  /-- WASM_SYM_*. -/
  flags : Nat
  deriving Repr, Inhabited

/-- Linking facts about one data segment. -/
structure Segment where
  name : String
  /-- Base two logarithm. -/
  align : Nat
  /-- WASM_SEG_FLAG_*. -/
  flags : Nat
  deriving Repr, Inhabited

/-- One of the things a COMDAT group keeps or drops together. Functions
are counted with imports, and sections are positions in `Module.customs`. -/
inductive Part where
  | func (index : Nat)
  | data (index : Nat)
  | custom (index : Nat)
  deriving DecidableEq, Hashable, Repr, Inhabited

structure Comdat where
  name : String
  parts : List Part
  deriving Repr, Inhabited

structure ObjectFile where
  path : String
  module : Module
  symbols : Array Symbol
  /-- One for each of `module.data`. -/
  segments : Array Segment
  /-- The fields in each function body, data segment and custom section,
  in the order of `module`. Offsets start at the contents of the item,
  after any size or header. -/
  code : Array (Array Fixup)
  data : Array (Array Fixup)
  custom : Array (Array Fixup)
  comdats : List Comdat
  /-- Priority and symbol of each constructor. -/
  inits : List (Nat × Nat)
  /-- Prefix and name: `+` for a feature that the code uses, `-` for one that
  the output must not use, or the older `=` for one that all inputs need. -/
  features : List (Char × String)
  deriving Inhabited

/-- WASM_SYMBOL_TLS, which `dylink.0` gives an exported thread-local. -/
def threadLocalExport : Nat := 0x100

/-- A shared module's `dylink.0` facts, for input and output alike. -/
structure Dylink where
  memorySize : Nat
  memoryAlign : Nat
  tableSize : Nat
  tableAlign : Nat
  needed : List String
  /-- Name and WASM_SYM_* flags. -/
  exports : List (String × Nat)
  /-- Module, name and flags. -/
  imports : List (String × String × Nat)
  runpaths : List String
  deriving Repr, Inhabited

inductive Input where
  | object (file : ObjectFile)
  | shared (path : String) (module : Module) (info : Dylink)
  /-- `whole` is --whole-archive. -/
  | archive (path : String) (members : Array ObjectFile) (whole : Bool)
  deriving Inhabited

/-- What an engine and a dynamic loader find in a finished module. -/
structure View where
  module : Module
  dylink : Option Dylink
  deriving Inhabited

end WasmLink
