import LinkReferenceDynamicFixups
import LinkReferenceDynamicProperties
import LinkReferenceDynamicSymbolic

/-! The files that a link takes and the order in which they are loaded. -/
namespace LinkReference.Dynamic
open Relr.Elf Relr.Elf.Objects

/-- The entry and ordered call displacement fields of a DT_INIT or
DT_FINI routine. All offsets are relative to the packed text. -/
structure Routine where
  entry : Nat
  fields : List Nat

def dataLabel (name : Name) : String :=
  if name == ascii ".data.rel.ro" || (ascii ".data.rel.ro.").isPrefixOf name then ".data.rel.ro"
  else ".data"

/-- The command-line spelling is part of an input occurrence. Two
different paths can have byte-identical files without DT_SONAME. -/
structure InputFile where
  bytes : ByteArray
  path : Option Name
  deriving DecidableEq

def InputFile.raw (b : ByteArray) : InputFile := ⟨b,none⟩

def InputFile.source (f : InputFile) (bias : Nat := 0) : Relr.Dynamic.Source :=
  ⟨f.bytes,bias,f.path⟩

def InputFile.place (libs runtime : List InputFile) :=
  (libs ++ runtime).indexed.map fun (i,lib) => lib.source ((i+1)*2^32)

def snapshots (libs runtime : List ByteArray) :=
  (libs ++ runtime).indexed.map fun (i,lib) => Relr.Dynamic.Source.mk lib ((i+1)*2^32) none

end LinkReference.Dynamic
