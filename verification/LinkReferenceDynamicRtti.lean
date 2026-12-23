import LinkReferenceDynamicClassNames
import LinkReferenceDynamic
import LinkReferenceInput

/-! Read Itanium class RTTI emitted by GCC and Clang. Accept complete classes
with the ABI access and virtual bits. Each VMI row carries a fixed offset or a signed
displacement to the virtual-base offset in the object’s vtable. -/
namespace LinkReference.Dynamic

def Cxx.stdlib := ascii "libstdc++.so.6"
def Cxx.abi := ascii "CXXABI_1.3"

namespace Rtti
open LinkObjects Relr.Elf Relr.Elf.Objects

def table (count : Nat) := ascii (match count with
  | 0 => "_ZTVN10__cxxabiv117__class_type_infoE"
  | 1 => "_ZTVN10__cxxabiv120__si_class_type_infoE"
  | _ => "_ZTVN10__cxxabiv121__vmi_class_type_infoE")

def spelling (name : Name) := ascii "_ZTS" ++ name.drop 4

structure Base where
  name : Name
  -- A virtual row stores the distance back from the address point.
  offset : Nat
  isVirtual : Bool
  isPublic : Bool
  deriving DecidableEq

def Base.word (a : Base) :=
  let access := if a.isPublic then 2 else 0
  if a.isVirtual then 2^64 - 256*a.offset + (access+1) else 256*a.offset + access

def Base.valid (a : Base) :=
  a.offset < 2^55 ∧ (a.isVirtual = true → 24 ≤ a.offset ∧ a.offset%8 = 0)

instance (a : Base) : Decidable a.valid := by unfold Base.valid; infer_instance

def shape (parents : List Base) :=
  -- A new vptr can displace even a single public nonvirtual base.
  if parents.length == 1 && parents.any (fun a => a.isVirtual || !a.isPublic || a.offset != 0) then 2
  else parents.length

def pointer (count i : Nat) := if count == 1 then 16 else 24 + 16*i

structure Node where
  name : Name
  parents : List Base
  flags : Nat
  id : Nat
  text : Nat
  deriving DecidableEq

def Node.ids (d : Node) := [d.id,d.text]

def find (ds : List Node) (name : Name) := ds.find? (·.name == name)

/-- The most-derived object owns one subobject per virtual base.
A fixed base belongs to a particular enclosing subobject. Retain
the chain of owners back to the last virtual edge or the root. -/
structure BaseId where
  name : Name
  owners : List Name
  deriving DecidableEq

def BaseId.via (parent : BaseId) (a : Rtti.Base) : BaseId :=
  ⟨a.name,if a.isVirtual then [] else parent.name :: parent.owners⟩

inductive Route (ds : List Node) : BaseId → List Base → BaseId → Prop
  | here {id} : Route ds id [] id
  | step {id d a rest target}
      (source : find ds id.name = some d) (edge : a ∈ d.parents)
      (tail : Route ds (id.via a) rest target) : Route ds id (a :: rest) target

/-- Classes without a vtable can still contain repeated subobjects.
Check the fixed part of every class separately. A virtual edge starts
its own fixed layout and only a vtable can supply its actual position. -/
abbrev FixedLayout := List (BaseId × Nat)

def fixedRows : List Node → Nat → BaseId → Nat → Option FixedLayout
  | _,0,_,_ => none
  | ds,n+1,id,pos => do
    let d ← find ds id.name
    let rows ← d.parents.mapM fun a =>
      if a.isVirtual then some [] else fixedRows ds n (id.via a) (pos+a.offset)
    return (id,pos) :: rows.flatten

def Fixed (ds : List Node) (root : BaseId) (l : FixedLayout) :=
  (root,0) ∈ l ∧ ∀ row ∈ l,
    (∀ other ∈ l, row.1.name = other.1.name → row.2 = other.2 → row.1 = other.1) ∧
    ∃ d ∈ find ds row.1.name, ∀ a ∈ d.parents, a.isVirtual = false →
      (row.1.via a,row.2+a.offset) ∈ l

instance (ds root l) : Decidable (Fixed ds root l) := by unfold Fixed; infer_instance

def separate (ds : List Node) (d : Node) :=
  let root : BaseId := ⟨d.name,[]⟩
  (fixedRows ds ds.length root 0).any fun l => decide (Fixed ds root l)

/-- Retain one name per reachable type, even when two paths lead
to a common virtual base. A repeated name on a path is a cycle. -/
def ancestry (ds : List Node) : Nat → Name → Option (List Name)
  | 0, _ => none
  | k+1, name => do
    let d ← find ds name
    let children ← d.parents.mapM fun a => ancestry ds k a.name
    let ns := name :: children.flatten.eraseDups
    guard ns.Nodup
    return ns

/-- One representative for every virtual target and one occurrence
for every fixed base edge. A duplicate in this list identifies a
type with distinct subobjects, including a mixed virtual/fixed pair. -/
def names (ds : List Node) (ns : List Name) :=
  let edges := (ns.filterMap (find ds)).flatMap (·.parents)
  let (virt,direct) := edges.partition (·.isVirtual)
  let shared := virt.map Base.name
  (direct.map Base.name ++ shared.eraseDups,shared)

/-- Two copies of a nonvirtual base can supply the same virtual edge
twice. Inspect its ancestors for the first such edge without expanding
every path from the most-derived class. -/
def inherited (ds : List Node) (objects : List Name) :=
  objects.any fun name => objects.count name > 1 &&
    (ancestry ds ds.length name).any fun sub =>
      (sub.filterMap (find ds)).any fun d => d.parents.any (·.isVirtual)

def hierarchy (ds : List Node) (ns : List Name) :=
  let (objects,shared) := names ds ns
  (if objects.Nodup then 0 else 1) +
    (if shared.Nodup ∧ inherited ds objects = false then 0 else 2)

/-- Clang also marks repeated non-virtual ancestors *within* a
shared virtual base. GCC omits that conservative extra bit. -/
def conservative (ds : List Node) (ns : List Name) :=
  let shared := ((ns.filterMap (find ds)).flatMap (·.parents)).filter (·.isVirtual)
  shared.any fun a => (shared.filter (·.name == a.name)).length > 1 &&
    (ancestry ds ds.length a.name).any fun sub =>
      (sub.filterMap (find ds)).any fun d => d.parents.any (!·.isVirtual)

def compatible (ds : List Node) (ns : List Name) (flags : Nat) :=
  let bits := hierarchy ds ns
  bits == flags || (flags == 3 && bits == 2 && conservative ds ns)

/-- Only __vmi_class_type_info stores the hierarchy bits. A compact
single-base descriptor can derive from a class with repeated or
shared ancestors. Its pointer at offset 16 is the base, not a header. -/
def verified (ds : List Node) (d : Node) :=
  (ancestry ds ds.length d.name).any fun ns =>
    if shape d.parents < 2 then d.flags == 0 else compatible ds ns d.flags

def retained (ds : List Node) :=
  ds.filter fun d => find ds d.name == some d

def validate (ds : List Node) : ResultOf (List Node) := do
  need (decide (ds.flatMap Node.ids).Nodup &&
    ds.all fun d => (find ds d.name).any (fun a => a.parents == d.parents))
    "inconsistent class definitions"
  let keep := retained ds
  need (ds.all (verified keep)) "invalid class hierarchy"
  need (keep.all (separate keep)) "overlapping fixed base subobjects"
  return keep

end Rtti

end LinkReference.Dynamic
