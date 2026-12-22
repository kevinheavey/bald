import MachoLinkInput

/-! What dyld and the unwinder find in a finished Mach-O image. A checker
fills this in from the bytes alone. It must not use any of the writer's
data. Addresses are the unslid ones in the file. -/
namespace MachoLink
open CoreLink

structure Segment where
  region : Region
  /-- VM_PROT_* that the segment may be given later. -/
  maximum : Nat
  flags : Nat
  deriving Repr, Inhabited

structure OutputSection where
  segment : String
  name : String
  address : Nat
  size : Nat
  offset : Nat
  align : Nat
  flags : Nat
  reserved1 : Nat
  reserved2 : Nat
  deriving Repr, Inhabited

structure Dependency where
  installName : String
  loading : Loading
  current : Nat
  compatibility : Nat
  deriving Repr, Inhabited

/-- Where dyld looks for a bound name. -/
inductive Origin where
  /-- A position in `View.dependencies`, counted from zero. -/
  | library (index : Nat)
  | self | main | flat
  /-- Weak definitions are shared by every image that has one. -/
  | weak
  deriving DecidableEq, Repr, Inhabited

inductive Word where
  /-- An address in this image, which moves with it. -/
  | rebase (address : Nat)
  | bind (origin : Origin) (name : String) (addend : Int) (optional : Bool)
  deriving DecidableEq, Repr, Inhabited

/-- Pointer authentication in arm64e images. -/
structure Auth where
  key : Nat
  diversity : Nat
  address : Bool
  deriving DecidableEq, Repr, Inhabited

/-- A pointer that dyld fills in. Chained fixups and the older opcode
streams both decode to these. -/
structure Pointer where
  address : Nat
  word : Word
  auth : Option Auth
  /-- The byte above the address of an arm64 pointer. -/
  high : Nat
  /-- Bound at the first call and not at load. -/
  delayed : Bool
  deriving Repr, Inhabited

inductive ExportTarget where
  | regular (address : Nat)
  | absolute (value : Nat)
  | threadLocal (address : Nat)
  /-- A dependency, and the name to find there. -/
  | reexport (library : Nat) (name : String)
  /-- The stub, and the resolver that picks its destination. -/
  | resolver (stub function : Nat)
  deriving DecidableEq, Repr, Inhabited

structure Export where
  name : String
  target : ExportTarget
  weak : Bool
  deriving Repr, Inhabited

/-- A row of `__unwind_info`, which lasts until the next one starts. -/
structure Unwind where
  start : Nat
  encoding : Nat
  /-- The address of the pointer to the personality function. -/
  personality : Option Nat
  lsda : Option Nat
  deriving DecidableEq, Repr, Inhabited

/-- The parts of a code signature that the kernel checks pages against. -/
structure Signature where
  identifier : String
  flags : Nat
  /-- Bytes of the file that the hashes cover. -/
  limit : Nat
  page : Nat
  hashes : Array ByteArray
  deriving Inhabited

structure View where
  arch : Arch
  /-- MH_EXECUTE, MH_DYLIB or MH_BUNDLE. -/
  kind : Nat
  flags : Nat
  platforms : List Platform
  /-- For dylibs. -/
  installName : Option String
  uuid : Option ByteArray
  /-- Address of the main function, and the requested stack size. -/
  entry : Option (Nat × Nat)
  segments : Array Segment
  sections : Array OutputSection
  dependencies : Array Dependency
  runpaths : List String
  pointers : Array Pointer
  exports : Array Export
  unwind : Array Unwind
  functionStarts : Array Nat
  symbols : Array Symbol
  signature : Option Signature
  deriving Inhabited

end MachoLink
