import LinkReferenceDynamicTlsLocalInput

/-! A DSO can bind an IE slot or a descriptor to a local or hidden
definition. GNU2 also permits a module-base descriptor followed by
DTPOFF32 operands. There is no symbol lookup or resolver import. -/
namespace LinkReference.Dynamic.TlsLocal
open Relr.Elf Relr.Elf.Objects
open Relr.Dynamic.Runtime (Record record)

inductive StaticForm where
  | ie | desc | dtp
  deriving DecidableEq

abbrev PrivateTarget := Option (String × Nat)

structure StaticKey where
  form : StaticForm
  target : PrivateTarget
  deriving DecidableEq

def StaticKey.kind (k : StaticKey) := if k.form == .ie then 18 else 36

structure StaticAccess where
  field : Nat
  key : StaticKey
  initial : Nat
  before : List Nat
  after : List Nat

def StaticAccess.direct (u : StaticAccess) := u.key.form == .dtp

end LinkReference.Dynamic.TlsLocal
