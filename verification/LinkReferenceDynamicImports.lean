import DynLazyGroup
import LinkReferenceDynamicLayout

/-! Resolve ordinary undefined names against direct libraries in command
order. Copy version names across files, never their private indices. -/
namespace LinkReference.Dynamic
open Relr.Elf Relr.Dynamic

structure Import where
  name : Name
  kind : Nat
  provider : Name
  version : Option Name
  deriving DecidableEq

def Import.requirement (i : Import) := i.version.map (i.provider,·)

def readLibrary (src : Source) : Except String Dso := do
  need (src.machine == 62 && src.elfType == 3) "expected x86-64 shared library"
  let ⟨o,_⟩ ← readLazyObject src
  need (!o.dir.pie) "executable dependency"
  return o

def versionNameOk (n : Name) :=
  !n.isEmpty && !n.contains 0 && !n.contains 64 && VersionTable.hash n != 0

/-- In an ET_REL name, a single '@' requests a specific version or
defines a non-default alias. '@@' is reserved for default definitions. -/
def spelling (raw : Name) : Except String (Name × Option Version) := do
  let named := fun base version hidden => do
    need (!List.isEmpty base && versionNameOk version) "invalid symbol version"
    pure (base,some (Version.mk version hidden none))
  match raw.splitOn 64 with
  | [base] => return (base,none)
  | [base,v] => named base v true
  | [base,[],v] => named base v false
  | _ => throw "invalid symbol version"

structure Offer extends Import where
  hidden : Bool

end LinkReference.Dynamic
