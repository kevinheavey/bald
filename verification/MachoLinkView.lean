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
  deriving DecidableEq, Hashable, Repr, Inhabited

inductive Word where
  /-- An address in this image, which moves with it. -/
  | rebase (address : Nat)
  | bind (origin : Origin) (name : String) (addend : Int) (optional : Bool)
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- Pointer authentication in arm64e images. -/
structure Auth where
  key : Nat
  diversity : Nat
  address : Bool
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- When dyld fills in a pointer. Older images can name one place at
several stages, and then the later one wins. -/
inductive Stage where
  | start
  /-- After every image is mapped, if any of them defines the name. -/
  | shared
  /-- At the first call. The number says where the pointer's instructions
  start in the lazy binding stream. -/
  | call (entry : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- A pointer that dyld fills in. Chained fixups and the older opcode
streams both decode to these. -/
structure Pointer where
  address : Nat
  word : Word
  auth : Option Auth := none
  /-- The byte above the address of an arm64 pointer. -/
  high : Nat := 0
  stage : Stage := .start
  deriving DecidableEq, Repr, Inhabited

inductive ExportTarget where
  | regular (address : Nat)
  | absolute (value : Nat)
  | threadLocal (address : Nat)
  /-- A dependency, and the name to find there. dyld follows it, but static
  linkers read here whether it is a thread-local. -/
  | reexport (library : Nat) (name : String) (threadLocal : Bool := false)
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

inductive Entry where
  /-- The main function, and the requested stack size. -/
  | main (address stack : Nat)
  /-- Where the kernel starts a program that has no loader. -/
  | thread (address : Nat)
  deriving DecidableEq, Repr, Inhabited

inductive Place where
  | undefined (origin : Origin) (optional : Bool)
  | absolute (value : Nat)
  /-- A position in `View.sections`, and an address. -/
  | inside (index address : Nat)
  /-- Another name for a symbol. -/
  | indirect (name : String)
  deriving DecidableEq, Repr, Inhabited

/-- A row of the symbol table. -/
structure OutputSymbol where
  name : String
  place : Place
  /-- N_EXT. -/
  external : Bool
  /-- N_PEXT. -/
  hidden : Bool
  desc : Nat
  deriving Repr, Inhabited

/-- What the indirect symbol table says about a slot or a stub. -/
inductive Indirect where
  /-- A position in `View.symbols`. -/
  | symbol (index : Nat)
  /-- A slot for something without a name outside the image. -/
  | unnamed
  deriving DecidableEq, Repr, Inhabited

/-- A table in `__LINKEDIT`, by its position in the file. -/
structure Table where
  name : String
  offset : Nat
  size : Nat
  deriving DecidableEq, Repr, Inhabited

structure View where
  arch : Arch
  /-- MH_EXECUTE, MH_DYLIB or MH_BUNDLE. -/
  kind : Nat
  flags : Nat
  /-- Bytes of the Mach header and the load commands. -/
  headers : Nat
  platforms : List Platform
  /-- For dylibs. -/
  install : Option Dependency
  /-- The program that loads this one. -/
  loader : Option String
  uuid : Option ByteArray
  entry : Option Entry
  /-- Functions to call at load, in order: from LC_ROUTINES_64, then
  `__init_offsets`. Pointers to initializers are in `pointers`. -/
  initializers : Array Nat
  segments : Array Segment
  sections : Array OutputSection
  dependencies : Array Dependency
  runpaths : List String
  /-- LC_SUB_FRAMEWORK, and LC_SUB_CLIENT. -/
  umbrella : Option String
  clients : List String
  pointers : Array Pointer
  /-- Names whose definition here is not weak and replaces weak ones. -/
  strong : List String
  exports : Array Export
  /-- Without debugging stabs. References to stabs do not occur. -/
  symbols : Array OutputSymbol
  indirect : Array Indirect
  tables : Array Table
  /-- The last three are for the unwinder, debuggers and the kernel.
  `Runtime.Contents.view` fills them in. -/
  unwind : Array Unwind := #[]
  functionStarts : Array Nat := #[]
  signature : Option Signature := none
  deriving Inhabited

end MachoLink
