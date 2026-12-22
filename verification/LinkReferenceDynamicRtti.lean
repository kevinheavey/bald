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

def imports : List Import := [0,1,2].map fun d => ⟨table d,1,Cxx.stdlib,some Cxx.abi⟩

def spelling (name : Name) := ascii "_ZTS" ++ name.drop 4

def localType (s : Objects.Symbol) :=
  s.info == 0x21 && s.other == 0 && s.sect != 0 && s.value == 0 &&
    (s.size == 16 || s.size == 24 || (s.size ≥ 40 && s.size % 16 == 8)) && user s.name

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

def Node.inFile (i : Nat) (d : Node) :=
  {d with id := d.id + LinkIndex.stride * i, text := d.text + LinkIndex.stride * i}

def Node.ids (d : Node) := [d.id,d.text]

private def target (b : ByteArray) (f : FileInfo) (p offset addend : Nat) :
    ResultOf Objects.Symbol := do
  need (number b p 8 == offset && number b (p+8) 4 == 1 && number b (p+16) 8 == addend)
    "invalid class pointer relocation"
  let some t := f.symbols[number b (p+12) 4]? | throw "missing class pointer symbol"
  return t

def readNode (b : ByteArray) (f : FileInfo) (md : Metadata) (s : Objects.Symbol) :
    ResultOf Node := do
  let some info := f.sections[s.sect]? | throw "missing class descriptor"
  let [r] := tablesFor f info | throw "expected class pointer table"
  let count := if s.size == 16 then 0 else if s.size == 24 then 1 else (s.size-24)/16
  let vmi := s.size > 24
  let form := if vmi then max count 2 else count
  let h := number b 40 8+64*s.sect
  need (localType s && info.kind == 1 && info.flags == 0x203 && info.size == s.size &&
    number b (h+48) 8 == 8 && number b info.start 16 == 0 &&
    (← nameAt b md.strings (number b h 4)) == ascii ".data.rel.ro." ++ s.name &&
    r.size == 24*(count+2) && (r.flags == 0x200 || r.flags == 0x240) &&
    md.object.groups.contains ⟨key s.name,[s.sect,r.index]⟩) "invalid class descriptor"
  let vt ← target b f r.start 0 16
  need (vt.name == table form && vt.info == 0x10 && vt.sect == 0 && vt.other == 0 &&
    vt.value == 0 && vt.size == 0) "unexpected class vtable"
  let n ← target b f (r.start+24) 8 0
  let some str := f.sections[n.sect]? | throw "missing class name"
  let bytes' := s.name.drop 4 ++ [0]
  let off := number b 40 8+64*n.sect
  need (n.name == spelling s.name && n.info == 0x21 && n.other == 0 &&
    n.value == 0 && n.size == bytes'.length && str.kind == 1 && str.flags == 0x202 &&
    str.size == n.size && (tablesFor f str).isEmpty &&
    (← nameAt b md.strings (number b off 4)) == ascii ".rodata." ++ n.name &&
    Relr.Store.read (bytes b) str.start str.size == bytes' &&
    md.object.groups.contains ⟨key n.name,[n.sect]⟩) "invalid class name"
  let hierarchy := if vmi then number b (info.start+16) 4 else 0
  if vmi then
    need (hierarchy < 4 && number b (info.start+20) 4 == count)
      "invalid class hierarchy header"
  let parents : List Base ← (List.range count).mapM fun i => do
    let atBase := pointer form i
    let base ← target b f (r.start+24*(i+2)) atBase 0
    need (localType base && number b (info.start+atBase) 8 == 0) "expected class base"
    let word := if vmi then number b (info.start+atBase+8) 8 else 2
    let virt := word % 2 == 1
    let off := if virt then 2^56-word/256 else word/256
    let a := Base.mk base.name off virt (word.testBit 1)
    need (decide a.valid && a.word == word) "invalid class base offset or flags"
    return a
  let direct : List Base := parents.filter (fun a => !a.isVirtual)
  -- A dynamic primary base can occur later in declaration order.
  -- It occupies offset zero even when an earlier base follows the vptr.
  -- Without such a base, leave room for the class's own vptr.
  need (shape parents == form && decide (parents.map Base.name).Nodup &&
    (direct.any (·.offset == 0) || direct.all (·.offset ≥ 8)) &&
    decide (direct.Pairwise fun (a b : Base) => a.offset ≤ b.offset ∨ b.offset = 0))
    "unsupported base offsets"
  return ⟨s.name,parents,hierarchy,s.sect,n.sect⟩

def read (b : ByteArray) (f : FileInfo) (md : Metadata) : ResultOf (List Node) := do
  let types := f.symbols.toList.filter fun s =>
    s.binding != 0 && s.sect != 0 && (ascii "_ZTI").isPrefixOf s.name
  let ds ← types.mapM (readNode b f md)
  need (decide (ds.flatMap Node.ids).Nodup && decide (ds.map Node.name).Nodup &&
    ds.all fun d => f.symbols.all fun s => s.binding == 0 ||
      ((s.sect != d.id || s.name == d.name) &&
       (s.sect != d.text || s.name == spelling d.name))) "duplicate or aliased class descriptor"
  return ds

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
