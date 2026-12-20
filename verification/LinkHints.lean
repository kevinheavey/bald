import LinkObjects
import LinkHistory

/-! Recover unlabeled addresses from already placed callers. These are
placement candidates only. The validator still checks the entire image. -/
namespace LinkObjects.Hints
open LinkPlan LinkResolve LinkLayout Relr.Elf Relr.Mapping

abbrev Addresses := List (Nat × Nat)

/-- Read the relocated value at its virtual address. Undo the place,
addend and target-symbol offset modulo 2^64. A SIZE field gives no
evidence about the address. -/
def recover (b : ByteArray) (ps : List Segment) (a : Site) (base symbol : Nat) : Option Nat := do
  if a.kind.isSize || a.kind == .literal then return ← none
  let pos := base + a.offset
  let w := a.kind.form.width
  let off ← mapRange ps b.size pos w
  let field : Field := ⟨a.kind,off,pos,0,a.addend⟩
  let value := a.kind.form.extend (number b off w) + field.base
  return ((value - a.addend - symbol) % modulus).toNat

def follow (j : Job) (b : ByteArray) (ps : List Segment) (known : Addresses)
    (a : Site) : Option (Nat × Nat) := do
  let k ← a.key
  let d ← lookup j.source.input k
  if (known.lookup d.sectionId).isSome then return ← none
  let base ← known.lookup a.owner
  let value ← recover b ps a base d.value
  return (d.sectionId,value)

def inferred (j : Job) (b : ByteArray) (ps : List Segment) (known : Addresses) :=
  ((sites j.source (oracle j.source.input)).filterMap (follow j b ps known)).eraseDups

def propagate (j : Job) (b : ByteArray) (ps : List Segment) : Nat → Addresses → Addresses
  | 0, known => known
  | n+1, known =>
    let extra := inferred j b ps known
    if extra.isEmpty then known else propagate j b ps n (extra ++ known)

end LinkObjects.Hints
