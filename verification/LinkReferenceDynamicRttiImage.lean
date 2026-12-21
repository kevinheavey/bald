import LinkReferenceDynamicRtti

/-! The vptr of a class descriptor names the runtime's address point,
16 bytes into the exported vtable. Its name and optional parent are
local, so those pointers use the executable's load bias instead. -/
namespace LinkReference.Dynamic.Rtti
open Relr.Elf Relr.Dynamic

structure Entry where
  name : Name
  parent : Option Name
  address : Nat
  text : Nat

def place (bases : LinkPlan.Layout) (d : Node) : Except String Entry := do
  let some a := bases.find? (·.id == d.id) | throw "unplaced class descriptor"
  let some t := bases.find? (·.id == d.text) | throw "unplaced class name"
  return ⟨d.name,d.parent,a.address,t.address⟩

def Entry.vtable (d : Entry) := table d.parent.isSome

def Entry.Installed (d : Entry) (ds : List Entry) (m : Map) (b : ByteArray) (o : Dso) :=
  let name := d.name.drop 4 ++ [0]
  o.raw.filter (·.name == d.name) = [⟨d.name,0x21,0,index m ".data.rel.ro",d.address⟩] ∧
  o.raw.filter (·.name == spelling d.name) = [⟨spelling d.name,0x21,0,index m ".rodata",d.text⟩] ∧
  Relr.Store.read (bytes b) d.text name.length = name ∧
  Relr.Dynamic.Request.mk (d.address+8) (.relative d.text) ∈ o.rs ∧
  (∀ n ∈ d.parent.toList, ∃ base ∈ ds, base.name = n ∧
    Relr.Dynamic.Request.mk (d.address+16) (.relative base.address) ∈ o.rs) ∧
  Cxx.stdlib ∈ o.dir.needed ∧
  ∃ i ∈ List.range o.raw.length, o.raw[i]? = some ⟨d.vtable,0x11,0,0,0⟩ ∧
    o.vers.entries[i]? = some (some ⟨Cxx.abi,false,some Cxx.stdlib⟩) ∧
    ∃ s ∈ o.symbols[i]?.toList, Relr.Dynamic.Request.mk d.address (.absolute s 16) ∈ o.rs

instance (d : Entry) (ds : List Entry) (m : Map) (b : ByteArray) (o : Dso) :
    Decidable (d.Installed ds m b o) := by
  unfold Entry.Installed
  infer_instance

end LinkReference.Dynamic.Rtti
