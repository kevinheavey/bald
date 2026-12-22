import LinkReferenceDynamicRuntimeCode
import LinkReferenceDynamicRuntimeCrt
import LinkReferenceDynamicArrays

/-! The three callback arrays are independently placed. Match their
application entries in input priority order. The system startup files
can add an entry before unnumbered application callbacks, after the
numbered priorities. Locate that entry by its code and check its slot
separately. Fini walks the resulting table in reverse. -/
namespace LinkReference.Dynamic.RuntimeCompare
namespace Startup
open Relr.Elf Relr.Mapping
open Relr.Dynamic.Runtime (Record)
open LinkArrays (Family)

variable {x : Subject} {b d : ByteArray}

def tags : Family → Nat × Nat
  | .preinit => (32,33)
  | .init => (25,27)
  | .fini => (26,28)

def count (x : Subject) (k : Family) :=
  ((Callbacks.find x.job k).map (·.sec.size)).getD 0 / 8

def base (s : Scan x b) (k : Family) :=
  (s.obj.dir.ts.lookup (tags k).1).getD 0

def length (s : Scan x b) (k : Family) :=
  (s.obj.dir.ts.lookup (tags k).2).getD 0

def Published (s : Scan x b) (k : Family) (n : Nat) :=
  if n = 0 then
    s.obj.dir.ts.lookup (tags k).1 = none ∧ s.obj.dir.ts.lookup (tags k).2 = none
  else
    (k = .preinit → x.job.startup.isSome = true) ∧
    s.obj.dir.ts.lookup (tags k).1 = some (base s k) ∧
    s.obj.dir.ts.lookup (tags k).2 = some (8*n) ∧
    0 < base s k ∧ base s k % 8 = 0 ∧
    (mapRange s.obj.dir.ss s.obj.src.bytes.size (base s k) (8*n)).isSome = true

instance (s : Scan x b) (k n) : Decidable (Published s k n) := by
  unfold Published
  split <;> infer_instance

def families : List Family := [.preinit,.init,.fini]

def Separate (s : Scan x b) :=
  ∀ i ∈ families, ∀ j ∈ families, i ≠ j →
    base s i + length s i ≤ base s j ∨ base s j + length s j ≤ base s i

instance (s : Scan x b) : Decidable (Separate s) := by unfold Separate; infer_instance

inductive Request where
  | relative (l : RuntimeLabel)
  | imported (a : Import)
  | symbolic (l : RuntimeLabel) (e : Export)

/-- Identify the requested function before reading either pointer.
A section-symbol relocation must land on a function entry. -/
def source (x : Subject) (k : Family) (i : Nat) : Option Request := do
  let ls := x.job.fixups.locals.filter fun r => r.source == Callbacks.label k && r.offset == 8*i
  let ps := x.job.pointers.filter fun r => r.source == Callbacks.label k && r.offset == 8*i
  match ls, ps with
  | [r], [] =>
    guard (r.label == ".text")
    let l ← x.labels.find? fun f => f.kind == 2 && f.label == r.label && f.offset == r.addend
    return .relative l
  | [], [r] =>
    guard (0 < r.sym && r.addend == 0)
    if let some a := x.job.imports[r.sym-1]? then
      guard (a.kind == 2)
      return .imported a
    let e ← x.job.exports[r.sym-x.job.imports.length-1]?
    guard (e.kind == 2)
    let l ← x.labels.find? fun f => f.kind == 2 && f.name == e.name && f.offset == e.value
    return .symbolic l e
  | _, _ => none

def Installed (s : Scan x b) (ref : Bool) (p : Nat) : Request → Prop
  | .relative l =>
    ∃ q ∈ (position x s.obj s.syms ref l).toOption, q.label = l ∧ Caller s ref q ∧
      Record.mk p 8 0 q.address false ∈ s.rows
  | .imported a =>
    ∃ r ∈ s.rows, r = Record.mk p 1 r.index 0 false ∧ Imported s.obj r.index a
  | .symbolic l e =>
    ∃ q ∈ (position x s.obj s.syms ref l).toOption, q.label = l ∧ Caller s ref q ∧
      ∃ r ∈ s.rows, r = Record.mk p 1 r.index 0 false ∧ Exported s.obj e q.address r.index

instance (s : Scan x b) (ref p r) : Decidable (Installed s ref p r) := by
  cases r <;> unfold Installed <;> infer_instance

def offset (gap : Option Nat) (i : Nat) :=
  match gap with
  | none => i
  | some g => if i < g then i else i+1

def slot (s : Scan x b) (k : Family) (gap : Option Nat) (i : Nat) :=
  base s k + 8*offset gap i

def gaps (s : Scan x b) (k : Family) : List (Option Nat) :=
  if k != .preinit && (s.obj.dir.ts.lookup 12).isSome then
    (List.range (count x k+1)).map some
  else [none]

def Supplemental (s : Scan x b) (k : Family) (gap : Option Nat) :=
  ∀ g ∈ gap, g ≤ count x k ∧ ∃ r ∈ s.rows,
    r = Record.mk (base s k + 8*g) 8 0 r.addend false ∧ Crt.supplemental (Crt.view s) k r.addend = true

def Agreement (l : Scan x b) (r : Scan x d) (k : Family) (gap : Option Nat) :=
  Published l k (count x k) ∧ Published r k (count x k + gap.toList.length) ∧
  Supplemental r k gap ∧
  ∀ i ∈ List.range (count x k), ∃ u ∈ source x k i,
    Installed l true (slot l k none i) u ∧ Installed r false (slot r k gap i) u

def Matches (l : Scan x b) (r : Scan x d) :=
  l.obj.dir.ts.lookup 12 = none ∧ l.obj.dir.ts.lookup 13 = none ∧
  Crt.direct (Crt.view r) = true ∧ Separate l ∧ Separate r ∧
  ∀ k ∈ families, ∃ g ∈ gaps r k, Agreement l r k g

instance (l : Scan x b) (r : Scan x d) : Decidable (Matches l r) := by
  unfold Matches Agreement Supplemental
  infer_instance

end Startup

structure Pair (x : Subject) (b : ByteArray) where
  reference : ByteArray
  linked : x.link = .ok reference
  left : Scan x reference
  right : Scan x b
  leanStart : Started left true
  otherStart : Started right false
  callbacks : Startup.Matches left right

def pair (x : Subject) (b : ByteArray) : Except String (Pair x b) := do
  let ⟨ref,h⟩ ← Extended.witness x.link
  let l ← scan x ref
  let r ← scan x b
  let ⟨hl⟩ ← checkEntry l true
  let ⟨hr⟩ ← checkEntry r false
  let ⟨hc⟩ ← Extended.require (Startup.Matches l r) "different startup callbacks"
  return ⟨ref,h,l,r,hl,hr,hc⟩

end LinkReference.Dynamic.RuntimeCompare
