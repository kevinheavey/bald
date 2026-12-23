import LinkReferenceDynamicGcTables

/-! The regular objects of a program with their startup code and COMDAT choices. -/

namespace LinkReference.Dynamic

namespace Libc
open Relr.Elf Relr.Elf.Objects

/-- Select the language-specific inputs once, before choosing an
ordinary or TLS-aware placement for the resulting program. -/
structure Program where
  files : List Batch.ObjectFile
  exceptions : List Exceptions.Input
  classes : List Rtti.Node
  startup : Batch.Startup
  table : Option Batch.Group
  helpers : List GcHelpers.Helper

end Libc

end LinkReference.Dynamic
