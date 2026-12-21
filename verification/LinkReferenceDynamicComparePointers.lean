import LinkReferenceDynamicCompareScope

/-! Compare pointer-bearing data in independently linked shared objects.
Use the regular inputs to distinguish pointer fields from ordinary bytes.
A target must be located independently of the pointer under test. -/
namespace LinkReference.Dynamic.Compare.Pointers
open Relr.Elf Relr.Dynamic

def locals (j : Job) (label : String) :=
  j.fixups.locals.filter (·.source == label)

def symbols (j : Job) (label : String) :=
  j.pointers.filter (·.source == label)

def sources (j : Job) := [".data",".data.rel.ro"].filter fun label =>
  !(locals j label).isEmpty || !(symbols j label).isEmpty

def inside (j : Job) (label : String) (i : Nat) : Bool :=
  let hit := fun p => decide (p ≤ i ∧ i < p+8)
  (locals j label).any (fun p => hit p.offset) || (symbols j label).any (fun r => hit r.offset)

/-- Require the exported offsets and sizes to agree before following
a pointer. Inferring a private target from the pointer itself could
conceal a redirected addend. -/
def area (j : Job) (o : Dso) (label : String) : Option (Nat × Nat) := do
  let p ← j.pieces.find? (·.label == label)
  let a ← (sharedBase j o p).toOption
  let n := p.sec.size
  guard (n > 0 && a+n < 2^47)
  if label == ".bss" then
    guard (ZeroTail o a n)
  else
    let b := o.src.bytes
    guard (Relr.Mapping.mapRange o.dir.ss b.size a n).isSome
    let flags := if p.sec.flags == 6 then 5 else if p.sec.flags == 3 then 6 else 4
    guard (o.dir.ss.indexed.any fun (i,s) => s.kind == 1 && s.vaddr ≤ a && a+n ≤ s.vaddr+s.filesz &&
      number b (number b 32 8 + 56*i + 4) 4 == flags)
  return (a,n)

def Relative (j : Job) (o : Dso) (base : Nat) (p : LocalPointer) :=
  ∃ t ∈ (area j o p.label).toList, p.addend < t.2 ∧
    (Request.mk (base+p.offset) (.relative (t.1+p.addend)) ∈ o.rs ∨
     Request.mk (base+p.offset) (.relr (t.1+p.addend)) ∈ o.rs)

instance (j o base p) : Decidable (Relative j o base p) := by
  unfold Relative
  infer_instance

variable {k l : Job} {b d : ByteArray}

def Absolute (g : Group k b) (h : Group l d) (a z : Nat) (r : Reference) :=
  ∃ s ∈ g.main.symbols, Request.mk (a+r.offset) (.absolute s r.addend) ∈ g.main.rs ∧
  ∃ t ∈ h.main.symbols, Request.mk (z+r.offset) (.absolute t r.addend) ∈ h.main.rs ∧
    Scope.key s = Scope.key t ∧ Scope.winner (scopeOf g.objects) s = Scope.winner (scopeOf h.objects) t

instance (g : Group k b) (h : Group l d) (a z r) : Decidable (Absolute g h a z r) := by
  unfold Absolute
  infer_instance

def Untouched (o : Dso) (i : Nat) := ∀ r ∈ o.rs, i < r.site ∨ r.site+8 ≤ i

instance (o i) : Decidable (Untouched o i) := by
  unfold Untouched
  infer_instance

def Same (j : Job) (g : Group k b) (h : Group l d) (label : String) :=
  ∃ x ∈ (area j g.main label).toList, ∃ y ∈ (area j h.main label).toList,
    x.2 = y.2 ∧
    (∀ p ∈ locals j label, p.offset+8 ≤ x.2 ∧
      Relative j g.main x.1 p ∧ Relative j h.main y.1 p) ∧
    (∀ r ∈ symbols j label, r.offset+8 ≤ x.2 ∧ Absolute g h x.1 y.1 r) ∧
    ∀ i ∈ List.range x.2, inside j label i = false →
      Untouched g.main (x.1+i) ∧ Untouched h.main (y.1+i) ∧
      g.main.mem (x.1+i) = h.main.mem (y.1+i)

instance (j) (g : Group k b) (h : Group l d) (label) : Decidable (Same j g h label) := by
  unfold Same
  infer_instance

structure Agreement (j : Job) (b : ByteArray) (libs : List ByteArray)
    extends Scope.Agreement j b libs where
  nonempty : sources j ≠ []
  fields : ∀ label ∈ sources j, Same j left right label

def compare (j : Job) (other : ByteArray) (libs : List ByteArray) :
    Except String (Agreement j other libs) := do
  let pair ← Scope.compare j other libs
  if used : sources j ≠ [] then
    if ok : ∀ label ∈ sources j, Same j pair.left pair.right label then
      return ⟨pair,used,ok⟩
    throw "different data, pointer target or placement"
  throw "expected data pointers"

end LinkReference.Dynamic.Compare.Pointers
