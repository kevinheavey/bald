import LinkReferenceDynamicRtti

/-! The vptr of a class descriptor names the runtime's address point,
16 bytes into the exported vtable. Its name and base descriptors are
local, so those pointers use the executable's load bias instead. -/
namespace LinkReference.Dynamic.Rtti
open Relr.Elf Relr.Dynamic

structure Entry where
  name : Name
  parents : List Base
  address : Nat
  text : Nat

def place (bases : LinkPlan.Layout) (d : Node) : Except String Entry := do
  let some a := bases.find? (·.id == d.id) | throw "unplaced class descriptor"
  let some t := bases.find? (·.id == d.text) | throw "unplaced class name"
  return ⟨d.name,d.parents,a.address,t.address⟩

def Entry.vtable (d : Entry) := table d.parents.length

def Entry.slot (d : Entry) (i : Nat) := d.address + pointer d.parents.length i

def Constant (o : Dso) (p value : Nat) :=
  peek 8 o.mem p = value ∧ ∀ r ∈ o.rs, p+8 ≤ r.site ∨ r.site+8 ≤ p

def Entry.Bases (d : Entry) (ds : List Entry) (o : Dso) :=
  (2 ≤ d.parents.length → Constant o (d.address+16) (d.parents.length*2^32)) ∧
  ∀ e ∈ d.parents.indexed,
    (∃ base ∈ ds, base.name = e.2.name ∧ rebaseRequest o (d.slot e.1) base.address ∈ o.rs) ∧
    if d.parents.length == 1 then e.2.offset = 0
    else Constant o (d.slot e.1+8) (e.2.offset*256+2) ∧ e.2.offset < 2^55

instance (d ds o) : Decidable (Entry.Bases d ds o) := by
  unfold Entry.Bases Constant
  infer_instance

def Entry.extent (d : Entry) := match d.parents.length with
  | 0 => 16
  | 1 => 24
  | n+2 => 24 + 16*(n+2)

def Entry.Sized (d : Entry) (o : Dso) :=
  ∀ p ∈ o.raw.indexed,
    (p.2.name = d.name → (Provider.image o).size p.1 = d.extent) ∧
    (p.2.name = spelling d.name → (Provider.image o).size p.1 = (d.name.drop 4).length + 1)

def Entry.Installed (d : Entry) (ds : List Entry) (m : Map) (b : ByteArray) (o : Dso) :=
  let name := d.name.drop 4 ++ [0]
  o.raw.filter (·.name == d.name) = [⟨d.name,0x21,0,index m ".data.rel.ro",d.address⟩] ∧
  o.raw.filter (·.name == spelling d.name) = [⟨spelling d.name,0x21,0,index m ".rodata",d.text⟩] ∧
  Relr.Store.read (bytes b) d.text name.length = name ∧
  rebaseRequest o (d.address+8) d.text ∈ o.rs ∧
  d.Bases ds o ∧ d.Sized o ∧
  Cxx.stdlib ∈ o.dir.needed ∧
  ∃ i ∈ List.range o.raw.length, o.raw[i]? = some ⟨d.vtable,0x11,0,0,0⟩ ∧
    o.vers.entries[i]? = some (some ⟨Cxx.abi,false,some Cxx.stdlib⟩) ∧
    ∃ s ∈ o.symbols[i]?.toList, Relr.Dynamic.Request.mk d.address (.absolute s 16) ∈ o.rs

instance (d : Entry) (ds : List Entry) (m : Map) (b : ByteArray) (o : Dso) :
    Decidable (d.Installed ds m b o) := by
  unfold Entry.Installed Entry.Sized
  infer_instance

end LinkReference.Dynamic.Rtti
