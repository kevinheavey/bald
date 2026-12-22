import LinkReferenceDynamicRuntimeScope

/-! A TLS provider can install an array entry through a dynamic
function reference. Changing another dependency can change
the winner while the consumer's own imports stay the same. -/
namespace LinkReference.Dynamic.RuntimeCompare.Application.Initializers
open Relr.Elf Relr.Dynamic
open Relr.Dynamic.Runtime (Record)
open TlsUse.Dependencies

structure Site where
  image : Object
  init : Bool
  row : Record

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
  ((ordered o rs init).filter (·.kind == 1)).map fun r => Site.mk o init r

variable {x y : TlsUse.Image} {a b : Object}

def sites (g : Group x a) : List Site :=
  g.libs.flatMap fun o =>
    if (names x).contains o.dir.soname then
      (Runtime.records o).toOption.toList.flatMap fun rs => array o rs true ++ array o rs false
    else []

structure Binding where
  init : Bool
  request : Import
  defined : Bool
  weak : Bool
  winner : Import
  deriving DecidableEq

def binding (s : Site) (ref w : Runtime.Entry) : Binding :=
  ⟨s.init,Copies.key ref,ref.sym.defined,ref.sym.weak,Copies.key w⟩

def key (os : List Object) (s : Site) : Option Binding := do
  let ref ← Runtime.atIndex s.image s.row.index
  let w ← (Runtime.choose false (Runtime.entries os) ref.sym).toOption.join
  return binding s ref w

def Same (l : Group x a) (r : Group y b) :=
  let ls := sites l
  let rs := sites r
  ls.length = rs.length ∧ ∀ pair ∈ ls.zip rs,
    ∃ k ∈ key (a::l.libs) pair.1, key (b::r.libs) pair.2 = some k

instance (l : Group x a) (r : Group y b) : Decidable (Same l r) := by
  unfold Same
  infer_instance

end LinkReference.Dynamic.RuntimeCompare.Application.Initializers
