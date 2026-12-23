import LinkReferenceDynamicExecTls
import Std.Data.HashMap.Basic

/-! Keep the identities of input definitions, including private
functions. A name is a hint for finding the corresponding code or
storage in a second image. These labels never enter the dynamic ABI. -/
namespace LinkReference.Dynamic
open Relr.Elf Relr.Elf.Objects

structure RuntimeLabel where
  name : Name
  kind : Nat
  label : String
  offset : Nat
  size : Nat
  inferred : Bool
  deriving DecidableEq

/-- Handwritten STT_FUNCs may omit .size. Stop at the next function or
object in that same input section, or at the end of the contribution.
The resulting extent bounds a comparison. The exported size stays zero. -/
def boundary (s : Objects.Symbol) (n : Nat) (symbols : List Objects.Symbol) :=
  symbols.foldl (fun stop t =>
    if t.sect == s.sect && (t.kind == 1 || t.kind == 2) && s.value < t.value then
      min stop t.value else stop) n

end LinkReference.Dynamic
