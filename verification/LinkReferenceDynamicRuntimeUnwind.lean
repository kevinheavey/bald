import LinkReferenceDynamicRuntimeRegistration
import LinkReferenceDynamicRuntimeShared

/-! For a PIE the unwind comparison includes the startup checks and,
when present, all executable TLS accesses. Reuse that exact pair of
images, including the candidate's independently supplied libraries. -/
namespace LinkReference.Dynamic.RuntimeCompare.Unwind
open Relr.Elf

variable {x : Subject} {b : ByteArray}

def Checked (p : Pair x b) :=
  (∃ c : Shared.Comparison x b, c.toPair = p) ∨
  (x.job.startup.isSome = true ∧
    ((x.tls.isEmpty = true ∧ x.imports.isEmpty = true) ∨
      ∃ c : Comparison x b, c.toPair = p))

def prepare (x : Subject) (b : ByteArray) (libs : List ByteArray) :
    Except String {p : Pair x b // Checked p} := do
  if hso : x.job.startup.isSome = true then
    if h : x.tls.isEmpty = true ∧ x.imports.isEmpty = true then
      need libs.isEmpty "expected TLS imports for independent runtime libraries"
      return ⟨← pair x b,.inr ⟨hso,.inl h⟩⟩
    let c ← compareTls x b libs
    return ⟨c.toPair,.inr ⟨hso,.inr ⟨c,rfl⟩⟩⟩
  let c ← Shared.compare x b libs
  return ⟨c.toPair,.inl ⟨c,rfl⟩⟩

structure Program (x : Subject) (b : ByteArray) extends Pair x b where
  tls : Checked toPair
  ranges : Alignment toPair
  first : Edges left true (ranges.hits.map (·.first))
  second : Edges right false (ranges.hits.map (·.second))
  firstHandle : Registered left true (ranges.hits.map (·.first))
  secondHandle : Registered right false (ranges.hits.map (·.second))

def program (x : Subject) (b : ByteArray) (libs : List ByteArray) :
    Except String (Program x b) := do
  let ⟨p,tls⟩ ← prepare x b libs
  let a ← align p
  let ⟨l⟩ ← Extended.require (Edges p.left true (a.hits.map (·.first))) "invalid reference control transfer"
  let ⟨r⟩ ← Extended.require (Edges p.right false (a.hits.map (·.second))) "changed runtime control transfer"
  let ⟨lh⟩ ← Extended.require (Registered p.left true (a.hits.map (·.first)))
    "invalid reference destructor handle"
  let ⟨rh⟩ ← Extended.require (Registered p.right false (a.hits.map (·.second)))
    "different runtime destructor handle"
  return ⟨p,tls,a,l,r,lh,rh⟩

end LinkReference.Dynamic.RuntimeCompare.Unwind
