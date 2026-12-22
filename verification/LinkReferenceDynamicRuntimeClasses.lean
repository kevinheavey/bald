import LinkReferenceDynamicRuntimeTables

/-! Reconstruct the RTTI graph from the physical vtable requests and
type-name strings. Local descriptors need no surviving symbol table.
For weak dynamic references keep the interposition name as well. -/
namespace LinkReference.Dynamic.RuntimeCompare.Unwind
open Relr.Elf
open Relr.Dynamic.Mixed (Image)
open Relr.Dynamic.Runtime (Record permission)
open Relr.Store (read)
open TlsCompare (initial)

def descriptors (y : Subject) : List Rtti.Entry :=
  match y.input with
  | .executable x => x.classes
  | .mixed x _ => x.classes

def weakName (o : Image) (rs : List Record) (p : Nat) : Option Name := do
  let r ← rs.find? (·.offset == p)
  guard (r.kind == 1)
  let d ← o.raw[r.index]?
  guard (d.shndx != 0)
  return d.name

def Weak (o : Image) (rs : List Record) (p v : Nat) :=
  ∃ e ∈ o.raw.indexed, e.2.value = v ∧ e.2.info = 0x21 ∧
    0 < e.2.shndx ∧ e.2.shndx < 0xff00 ∧ e.2.visibility = 0 ∧
    e.1 ∉ o.ver.locals ∧ o.ver.entries[e.1]? = some none ∧
    (e.2.name.take 4 = ascii "_ZTI" ∨ e.2.name.take 4 = ascii "_ZTS") ∧
    weakName o rs p = some e.2.name ∧ Record.mk p 1 e.1 0 false ∈ rs

instance (o rs p v) : Decidable (Weak o rs p v) := by unfold Weak; infer_instance

def pointers (o : Image) (rs : List Record) : Rtti.Pointers where
  relative p v := (weakName o rs p = none ∧ Record.mk p 8 0 v false ∈ rs) ∨ Weak o rs p v
  absolute p i a := Record.mk p 1 i a false ∈ rs
  constant p v := Mapped o rs p 8 ∧ peek 8 (initial o) p = v

instance (o rs p v) : Decidable ((pointers o rs).relative p v) := by
  dsimp only [pointers]
  infer_instance

def Known (o : Image) (name : Name) (addr : Nat) :=
  ∀ d ∈ o.raw,
    (d.name = name → d.value = addr ∧ 0 < d.shndx ∧ d.info = 0x21) ∧
    (d.value = addr → d.shndx ≠ 0 → d.info = 0x21 →
      (d.name.take 4 = ascii "_ZTI" ∨ d.name.take 4 = ascii "_ZTS") → d.name = name)

instance (o name addr) : Decidable (Known o name addr) := by unfold Known; infer_instance

def Vtable (d : Rtti.Entry) : Import := ⟨d.vtable,1,Cxx.stdlib,some Cxx.abi⟩

def Descriptor (o : Image) (rs : List Record) (ds : List Rtti.Entry) (d : Rtti.Entry) :=
  let name := d.name.drop 4 ++ [0]
  let i := o.raw.findIdx (·.name == d.vtable)
  let ps := pointers o rs
  d.address%8 = 0 ∧ permission o d.address d.extent 2 = true ∧
  Known o d.name d.address ∧ Known o (Rtti.spelling d.name) d.text ∧
  Mapped o rs d.text name.length ∧ permission o d.text name.length 1 = false ∧
  read (initial o) d.text name.length = name ∧ d.Sized o ∧
  Imported o i (Vtable d) ∧ ps.absolute d.address i 16 ∧
  ps.relative (d.address+8) d.text ∧ Rtti.user d.name ∧ d.Bases ds ps

instance (o rs ds d) : Decidable (Descriptor o rs ds d) := by
  dsimp only [Descriptor,Rtti.Entry.Sized,Rtti.Entry.Bases,pointers]
  infer_instance

def reference (o : Image) (rs : List Record) (p : Nat) : Option Nat := do
  let r ← rs.find? (·.offset == p)
  if r.kind == 8 then return r.addend
  guard (r.kind == 1 && r.addend == 0)
  let d ← o.raw[r.index]?
  guard (d.shndx != 0)
  return d.value

def locate (o : Image) (rs : List Record) (d : Rtti.Entry) : Except String Rtti.Entry := do
  let i := o.raw.findIdx (·.name == d.vtable)
  let name := d.name.drop 4 ++ [0]
  let candidates := rs.filterMap fun r => do
    guard (r.kind == 1 && r.index == i && r.addend == 16)
    let text ← reference o rs (r.offset+8)
    guard (read (initial o) text name.length == name)
    return {d with address := r.offset,text}
  let [result] := candidates | throw "missing or ambiguous runtime class descriptor"
  return result

def shape (d : Rtti.Entry) := (d.name,d.parents,d.flags)

def linkage (o : Image) (rs : List Record) (d : Rtti.Entry) :=
  ((d.address+8) :: (List.range d.parents.length).map d.slot).map (weakName o rs)

variable {x : Subject} {b : ByteArray}

structure Classes (s : Scan x b) where
  nodes : List Rtti.Entry
  same : nodes.map shape = (descriptors x).map shape
  unique : (nodes.map (·.name)).Nodup
  valid : ∀ d ∈ nodes, Descriptor s.obj s.rows nodes d

def classes (s : Scan x b) : Except String (Classes s) := do
  let ds ← (descriptors x).mapM (locate s.obj s.rows)
  let ⟨same⟩ ← Extended.require (ds.map shape = (descriptors x).map shape) "different class hierarchy"
  let ⟨unique⟩ ← Extended.require (ds.map (·.name)).Nodup "ambiguous runtime class"
  let ⟨ok⟩ ← Extended.require (∀ d ∈ ds, Descriptor s.obj s.rows ds d) "different runtime class descriptor"
  return ⟨ds,same,unique,ok⟩

end LinkReference.Dynamic.RuntimeCompare.Unwind
