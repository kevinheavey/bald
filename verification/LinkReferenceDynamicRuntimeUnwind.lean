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

structure Prepared (x : Subject) (b : ByteArray) where
  pair : Pair x b
  tls : Checked pair
  application : Application.Agreement pair

def prepare (x : Subject) (b : ByteArray) (libs : List ByteArray) :
    Except String (Prepared x b) := do
  if hso : x.job.startup.isSome = true then
    if h : x.tls.isEmpty = true ∧ x.imports.isEmpty = true then
      let p ← pair x b
      return ⟨p,.inr ⟨hso,.inl h⟩,← Application.check p libs⟩
    let c ← compareTls x b libs
    return ⟨c.toPair,.inr ⟨hso,.inr ⟨c,rfl⟩⟩,c.application⟩
  let c ← Shared.compare x b libs
  return ⟨c.toPair,.inl ⟨c,rfl⟩,c.application⟩

structure Program (x : Subject) (b : ByteArray) extends Pair x b where
  tls : Checked toPair
  application : Application.Agreement toPair
  ranges : Alignment toPair
  first : Edges left true (ranges.hits.map (·.first))
  second : Edges right false (ranges.hits.map (·.second))
  firstHandle : Registered left true (ranges.hits.map (·.first))
  secondHandle : Registered right false (ranges.hits.map (·.second))

def program (x : Subject) (b : ByteArray) (libs : List ByteArray) :
    Except String (Program x b) := do
  let ⟨p,tls,app⟩ ← prepare x b libs
  let a ← align p
  let ⟨l⟩ ← Extended.require (Edges p.left true (a.hits.map (·.first))) "invalid reference control transfer"
  let ⟨r⟩ ← Extended.require (Edges p.right false (a.hits.map (·.second))) "changed runtime control transfer"
  let ⟨lh⟩ ← Extended.require (Registered p.left true (a.hits.map (·.first)))
    "invalid reference destructor handle"
  let ⟨rh⟩ ← Extended.require (Registered p.right false (a.hits.map (·.second)))
    "different runtime destructor handle"
  return ⟨p,tls,app,a,l,r,lh,rh⟩

end LinkReference.Dynamic.RuntimeCompare.Unwind
