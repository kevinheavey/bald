import LinkReferenceDynamicRuntimeGroup
import LinkReferenceDynamicRuntimeFragments

/-! Account for every symbolic array entry or direct PLT call in
the startup routines of each application library. Another dependency
can change the winner while the consumer's imports stay the same. -/
namespace LinkReference.Dynamic.RuntimeCompare.Application.Initializers
open Relr.Elf Relr.Dynamic
open Relr.Dynamic.Runtime (Record)
open TlsUse.Dependencies

structure Site where
  image : Object
  init : Bool
  row : Record
  direct : Bool := false

/-- The callback's position comes from the destination address.
The physical relocation table can use a different order.
Finalization runs from the end of the array. -/
def ordered (o : Object) (rs : List Record) (init : Bool) : List Record :=
  let p := (o.dir.ts.lookup (if init then 25 else 26)).getD 0
  let n := (o.dir.ts.lookup (if init then 27 else 28)).getD 0
  let rows := rs.filter fun r => (r.kind == 1 || r.kind == 8) && p ≤ r.offset && r.offset+8 ≤ p+n
  let ordered := rows.mergeSort fun a b => decide (a.offset ≤ b.offset)
  if init then ordered else ordered.reverse

def array (o : Object) (rs : List Record) (init : Bool) :=
  ((ordered o rs init).filter (·.kind == 1)).map fun r => Site.mk o init r false

def jump (v : Crt.View) (f : Nat) : Option Record :=
  let slot := cell v.obj f false
  v.rows.find? fun r => r.offset == slot && (r.kind == 6 || r.kind == 7) &&
    r.addend == 0 && decide (Branch v.obj v.rows f false slot r.index)

def calls (v : Crt.View) (init : Bool) :=
  let tag := if init then 12 else 13
  if decide (Crt.Checked v tag) then
    ((Crt.trace v tag).fields.filterMap (jump v)).map fun r => Site.mk v.obj init r true
  else []

variable {x y : TlsUse.Dependencies.Program} {a b : Object}

def sites (g : Group x a) : List Site :=
  g.libs.flatMap fun o => (Runtime.records o).toOption.toList.flatMap fun rs =>
    let v := Crt.View.mk o rs
    calls v true ++ array o rs true ++ array o rs false ++ calls v false

structure Binding where
  init : Bool
  direct : Bool
  request : Import
  defined : Bool
  weak : Bool
  winner : Import
  deriving DecidableEq

def binding (s : Site) (ref w : Runtime.Entry) : Binding :=
  ⟨s.init,s.direct,Copies.key ref,ref.sym.defined,ref.sym.weak,Copies.key w⟩

def selection (os : List Object) (s : Site) : Option (Runtime.Entry × Runtime.Entry) := do
  let ref ← Runtime.atIndex s.image s.row.index
  let w ← (Runtime.choose false (Runtime.entries os) ref.sym).toOption.join
  return (ref,w)

/-- The dynamic request must actually be installed in this library's
relocation batch, including the winner carried by a lazy PLT plan. -/
def Placed (g : Group x a) (s : Site) (w : Runtime.Entry) :=
  let os := a::g.libs
  let r := s.row
  let o := s.image
  appRow x a o r = true ∧ w.raw.info % 16 = 2 ∧ 0 < w.raw.shndx ∧ w.raw.shndx < 0xff00 ∧
  (∃ d ∈ os, w.sym.owner = d.dir.soname ∧ w.sym.addr = d.src.bias+w.raw.value ∧
    TlsCrt.Target d w.raw.value) ∧
  ∃ c ∈ g.batches.flatten,
    (Runtime.lowerCell (Extended.config fun _ _ => 0) os [] o r).toOption = some c ∧
    c.site = o.src.bias+r.offset ∧
    (c.action = .data (Runtime.word w.sym.addr) ∨
      (r.kind = 7 ∧ c.action = .jump (o.src.bias+peek 8 (TlsCompare.initial o) r.offset)
        (some ⟨.direct w.sym.addr,0⟩)))

instance (g : Group x a) (s w) : Decidable (Placed g s w) := by
  unfold Placed TlsCrt.Target
  infer_instance

def Same (l : Group x a) (r : Group y b) :=
  let ls := sites l
  let rs := sites r
  ls.length = rs.length ∧ ∀ p ∈ ls.zip rs,
    ∃ u ∈ selection (a::l.libs) p.1, ∃ v ∈ selection (b::r.libs) p.2,
      binding p.1 u.1 u.2 = binding p.2 v.1 v.2 ∧ Placed l p.1 u.2 ∧ Placed r p.2 v.2

instance (l : Group x a) (r : Group y b) : Decidable (Same l r) := by
  unfold Same
  infer_instance

end LinkReference.Dynamic.RuntimeCompare.Application.Initializers
