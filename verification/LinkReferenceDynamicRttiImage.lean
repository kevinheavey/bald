import LinkReferenceDynamicRtti

/-! The vptr of a class descriptor names the runtime's address point,
16 bytes into the exported vtable. Its name and base descriptors are
local, so those pointers use the executable's load bias instead. -/
namespace LinkReference.Dynamic.Rtti
open Relr.Elf Relr.Dynamic

structure Entry where
  name : Name
  parents : List Base
  flags : Nat
  address : Nat
  text : Nat

def place (bases : LinkPlan.Layout) (d : Node) : Except String Entry := do
  let some a := bases.find? (·.id == d.id) | throw "unplaced class descriptor"
  let some t := bases.find? (·.id == d.text) | throw "unplaced class name"
  return ⟨d.name,d.parents,d.flags,a.address,t.address⟩

def Entry.form (d : Entry) := shape d.parents

def Entry.vtable (d : Entry) := table d.form

def Entry.slot (d : Entry) (i : Nat) := d.address + pointer d.form i

def Constant (o : Dso) (p value : Nat) :=
  peek 8 o.mem p = value ∧ ∀ r ∈ o.rs, p+8 ≤ r.site ∨ r.site+8 ≤ p

-- The ordinary loader represents symbolic requests by their expressions.
-- The TLS loader uses physical indices and variable-width cells.
structure Pointers where
  relative : Nat → Nat → Prop
  absolute : Nat → Nat → Nat → Prop
  constant : Nat → Nat → Prop

def ordinary (o : Dso) : Pointers where
  relative site v := rebaseRequest o site v ∈ o.rs
  absolute site i a := ∃ s ∈ o.symbols[i]?.toList, Relr.Dynamic.Request.mk site (.absolute s a) ∈ o.rs
  constant := Constant o

def Entry.Bases (d : Entry) (ds : List Entry) (ps : Pointers) :=
  (2 ≤ d.form → ps.constant (d.address+16) (d.parents.length*2^32 + d.flags) ∧
    (d.flags = 0 ∨ d.flags = 2 ∨ d.flags = 3)) ∧
  ∀ e ∈ d.parents.indexed,
    (∃ base ∈ ds, base.name = e.2.name ∧ ps.relative (d.slot e.1) base.address) ∧
    if d.form == 1 then e.2.offset = 0 ∧ e.2.isVirtual = false ∧ e.2.isPublic = true
    else ps.constant (d.slot e.1+8) e.2.word ∧ e.2.valid

def Entry.extent (d : Entry) :=
  if d.form == 0 then 16 else if d.form == 1 then 24 else 24+16*d.parents.length

def Entry.Sized (d : Entry) (o : Mixed.Image) :=
  ∀ p ∈ o.raw.indexed,
    (p.2.name = d.name → o.size p.1 = d.extent) ∧
    (p.2.name = spelling d.name → o.size p.1 = (d.name.drop 4).length + 1)

def Entry.Checked (d : Entry) (ds : List Entry) (m : Map) (b : ByteArray)
    (o : Mixed.Image) (ps : Pointers) :=
  let name := d.name.drop 4 ++ [0]
  o.raw.filter (·.name == d.name) = [⟨d.name,0x21,0,index m ".data.rel.ro",d.address⟩] ∧
  o.raw.filter (·.name == spelling d.name) = [⟨spelling d.name,0x21,0,index m ".rodata",d.text⟩] ∧
  Relr.Store.read (bytes b) d.text name.length = name ∧
  ps.relative (d.address+8) d.text ∧
  d.Bases ds ps ∧ d.Sized o ∧
  Cxx.stdlib ∈ o.dir.needed ∧
  ∃ i ∈ List.range o.raw.length, o.raw[i]? = some ⟨d.vtable,0x11,0,0,0⟩ ∧
    o.ver.entries[i]? = some (some ⟨Cxx.abi,false,some Cxx.stdlib⟩) ∧
    ps.absolute d.address i 16

def Entry.Installed (d : Entry) (ds : List Entry) (m : Map) (b : ByteArray) (o : Dso) :=
  d.Checked ds m b (Provider.image o) (ordinary o)

instance (d : Entry) (ds : List Entry) (m : Map) (b : ByteArray) (o : Dso) :
    Decidable (d.Installed ds m b o) := by
  dsimp only [Entry.Installed,Entry.Checked,Entry.Sized,Entry.Bases,ordinary,Constant]
  infer_instance

end LinkReference.Dynamic.Rtti
