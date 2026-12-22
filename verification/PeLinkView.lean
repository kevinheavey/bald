import PeLinkInput

/-! What the Windows loader finds in a finished PE file. A checker fills
this in from the bytes alone. It must not use any of the writer's data.
Addresses are relative to the image base unless they say otherwise. -/
namespace PeLink
open CoreLink

/-- Bytes in a pointer. -/
def Machine.width : Machine → Nat
  | .i386 => 4
  | .x64 | .arm64 => 8

structure Import where
  library : String
  /-- Loaded at the first call and not at startup. -/
  delayed : Bool
  /-- Address of each slot, and what the loader puts there. -/
  slots : Array (Nat × ImportName)
  deriving Repr, Inhabited

inductive ExportTarget where
  | address (rva : Nat)
  | forward (name : String)
  deriving DecidableEq, Repr, Inhabited

structure Export where
  ordinal : Nat
  /-- Several names can share an ordinal, and some ordinals have none. -/
  names : List String
  target : ExportTarget
  deriving Repr, Inhabited

/-- A function's row in the exception directory. -/
structure Unwind where
  start : Nat
  stop : Nat
  /-- The address of the unwind record, or ARM64's packed form. -/
  data : Nat
  packed : Bool
  deriving DecidableEq, Repr, Inhabited

structure Tls where
  start : Nat
  stop : Nat
  index : Nat
  callbacks : List Nat
  /-- Zero bytes that follow the template. -/
  zeros : Nat
  align : Nat
  deriving DecidableEq, Repr, Inhabited

structure View where
  machine : Machine
  /-- IMAGE_FILE_DLL. -/
  library : Bool
  /-- The preferred address of the image. -/
  base : Nat
  /-- Absent in a DLL without an entry point. -/
  entry : Option Nat
  /-- IMAGE_SUBSYSTEM_*. -/
  subsystem : Nat
  /-- IMAGE_FILE_*. -/
  characteristics : Nat
  /-- IMAGE_DLLCHARACTERISTICS_*. -/
  protections : Nat
  imageSize : Nat
  headerSize : Nat
  sectionAlign : Nat
  fileAlign : Nat
  /-- Reserve, then commit. -/
  stack : Nat × Nat
  heap : Nat × Nat
  /-- Names are as in the section table, where a long one is a reference
  such as `/4` to the string table. -/
  regions : Array Region
  /-- Address and size by IMAGE_DIRECTORY_ENTRY_*. The certificate table
  is the exception and gives a file position. -/
  directories : Array (Nat × Nat)
  imports : Array Import
  /-- Where the handle of each delayed DLL is stored once it is loaded, in
  the order of `imports`. -/
  handles : Array Nat
  /-- The name the DLL gives itself. -/
  exportName : Option String
  exports : Array Export
  /-- Address and IMAGE_REL_BASED_* of each field to rebase, without padding. -/
  relocations : Array (Nat × Nat)
  unwind : Array Unwind
  tls : Option Tls
  deriving Repr, Inhabited

end PeLink
