import LinkReferenceDynamicRustStd
import LinkReferenceDynamicRtti

/-! The external language ABI and the indirections used by GNU and LLVM
personality and exception type encodings on Linux x86-64. -/
namespace LinkReference.Dynamic
namespace Cxx
open LinkObjects Relr.Elf Relr.Elf.Objects

def personality := ascii "__gxx_personality_v0"
def reference := ascii "DW.ref.__gxx_personality_v0"

def standard := ascii "GLIBCXX_3.4"

def typeVersion (name : Name) :=
  ((builtins.lookup name).map Prod.fst).getD standard

def types : List Import :=
  typeNames.map fun n => ⟨n,1,stdlib,some (typeVersion n)⟩

end Cxx
namespace Exceptions
open LinkObjects Relr.Elf Relr.Elf.Objects

inductive Language where
  | cxx
  | rust (soname : Name)
  deriving DecidableEq

/-- Empty SONAME denotes a definition selected from regular inputs.
The dynamic reader always requires a nonempty libstd SONAME. -/
def Language.staticRust := Language.rust []

def Language.rustStd : Language → Bool
  | .cxx => false
  | .rust _ => true

def Language.personality : Language → Name
  | .cxx => Cxx.personality
  | .rust _ => RustStd.personality

def Language.reference : Language → Name
  | .cxx => Cxx.reference
  | .rust _ => ascii "DW.ref.rust_eh_personality"

structure Slot where
  id : Nat
  reference : Name
  target : Name
  offset : Nat
  deriving DecidableEq

structure Handler where
  index : Nat
  slot : Slot

end Exceptions

end LinkReference.Dynamic
