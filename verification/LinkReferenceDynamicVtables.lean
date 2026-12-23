import LinkReferenceDynamicRtti

/-! Itanium class vtables, construction tables and VTTs. GCC groups
the whole family under the complete table. Clang also emits separate
groups and can omit all construction data after inlining. -/
namespace LinkReference.Dynamic.Vtables
open LinkObjects Relr.Elf Relr.Elf.Objects

def construction (name : Name) := (ascii "_ZTC").isPrefixOf name

structure Pointer where
  slot : Nat
  target : Objects.Symbol
  addend : Nat

structure Table where
  name : Name
  sec : Section
  pointers : List Pointer

structure Point where
  start : Nat
  address : Nat
  owner : Int

open Rtti (BaseId)

abbrev Layout := List (BaseId × Int)

/-- A virtual edge selects a signed offset from the enclosing
subobject's own address point. A construction table can refer back
to a base preceding the subobject under construction. -/
def child (b : ByteArray) (t : Table) (ps : List Point) (pos : Int) (a : Rtti.Base) :
    Option Int := do
  let displacement ← if a.isVirtual then do
    let [p] := ps.filter (·.owner == pos) | none
    guard (p.start+a.offset ≤ p.address)
    pure (LinkLayout.signed64 (number b (t.sec.start+p.address-a.offset) 8))
  else pure (Int.ofNat a.offset)
  let next := pos + displacement
  guard ((0 ≤ next || (construction t.name && -(2^55 : Int) < next)) && next < (2^55 : Int))
  return next

/-- Visit each subobject once. Check every edge against the result below,
including edges that did not discover a new type. -/
def walk (b : ByteArray) (t : Table) (ps : List Point) (ds : List Rtti.Node) :
    Nat → BaseId → Int → Layout → ResultOf Layout
  | 0, _, _, _ => throw "cyclic vtable hierarchy"
  | fuel+1, id, pos, seen => do
    if (seen.lookup id).isSome then return seen
    let some d := Rtti.find ds id.name | throw "missing vtable class"
    let mut found := (id,pos) :: seen
    for a in d.parents do
      let some next := child b t ps pos a | throw "invalid virtual base slot"
      found ← walk b t ps ds fuel (id.via a) next found
    return found

def Closed (b : ByteArray) (t : Table) (ps : List Point) (ds : List Rtti.Node)
    (root : BaseId) (l : Layout) :=
  (root,(0 : Int)) ∈ l ∧ ∀ row ∈ l, l.lookup row.1 = some row.2 ∧
    (∀ other ∈ l, row.1.name = other.1.name → row.2 = other.2 → row.1 = other.1) ∧
    ∃ d ∈ ds, Rtti.find ds row.1.name = some d ∧
      ∀ a ∈ d.parents, ∃ e ∈ l, e.1 = row.1.via a ∧ child b t ps row.2 a = some e.2

instance (b : ByteArray) (t : Table) (ps : List Point) (ds : List Rtti.Node)
    (root : BaseId) (l : Layout) : Decidable (Closed b t ps ds root l) := by
  unfold Closed
  infer_instance

def placed (b : ByteArray) (t : Table) (ps : List Point) (ds : List Rtti.Node)
    (root : BaseId) : ResultOf Layout := do
  let l ← walk b t ps ds ds.length root 0 []
  need (decide (Closed b t ps ds root l)) "inconsistent virtual base position"
  return l

end LinkReference.Dynamic.Vtables
