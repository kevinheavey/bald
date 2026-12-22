import CoreLink

/-! The contents of a WebAssembly module. An object file and a finished
module are both one of these, so both sides share this type and its
decoder. Every index space starts with the imports. -/
namespace WasmLink
open CoreLink

inductive ValType where
  | i32 | i64 | f32 | f64 | v128
  /-- A heap type as its signed number: negative for the abstract ones
  such as func (-16) and extern (-17), otherwise a type index. -/
  | ref (nullable : Bool) (heap : Int)
  deriving DecidableEq, Repr, Inhabited

structure FuncType where
  params : List ValType
  results : List ValType
  deriving DecidableEq, Repr, Inhabited

structure Limits where
  min : Nat
  max : Option Nat
  shared : Bool
  /-- 64-bit addresses. -/
  wide : Bool
  /-- Base two logarithm of a custom page size. -/
  page : Option Nat
  deriving DecidableEq, Repr, Inhabited

structure TableType where
  element : ValType
  limits : Limits
  deriving DecidableEq, Repr, Inhabited

structure GlobalType where
  type : ValType
  mutable : Bool
  deriving DecidableEq, Repr, Inhabited

/-- What an import supplies. Functions and tags give a type index. -/
inductive External where
  | func (type : Nat)
  | table (type : TableType)
  | memory (limits : Limits)
  | global (type : GlobalType)
  | tag (type : Nat)
  deriving DecidableEq, Repr, Inhabited

structure Import where
  module : String
  name : String
  item : External
  deriving DecidableEq, Repr, Inhabited

/-- The five kinds of index that can be exported. -/
inductive Space where
  | func | table | memory | global | tag
  deriving DecidableEq, Repr, Inhabited

structure Export where
  name : String
  space : Space
  index : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Instructions are kept as bytes, with the final `end`. -/
abbrev Expr := ByteArray

structure Function where
  type : Nat
  /-- Local declarations and code, without the size before them. -/
  body : ByteArray
  deriving Inhabited

structure Global where
  type : GlobalType
  init : Expr
  deriving Inhabited

inductive Placement where
  | active (index : Nat) (offset : Expr)
  | passive
  | declared
  deriving Inhabited

structure Element where
  placement : Placement
  /-- A segment of bare function indices is read as `ref func`, which has
  no null. -/
  type : ValType
  /-- One expression for each entry. A bare function index is read as
  `ref.func` of it. -/
  items : Array Expr
  deriving Inhabited

structure Data where
  /-- Never `declared`. -/
  placement : Placement
  bytes : ByteArray
  deriving Inhabited

structure Custom where
  name : String
  data : ByteArray
  deriving Inhabited

structure Module where
  types : Array FuncType := #[]
  imports : Array Import := #[]
  /-- Functions, tables, memories, tags and globals defined here. -/
  functions : Array Function := #[]
  tables : Array TableType := #[]
  memories : Array Limits := #[]
  /-- Type indices. -/
  tags : Array Nat := #[]
  globals : Array Global := #[]
  exports : Array Export := #[]
  start : Option Nat := none
  elements : Array Element := #[]
  data : Array Data := #[]
  /-- In file order, whatever sections they stand between. -/
  customs : Array Custom := #[]
  deriving Inhabited

end WasmLink
