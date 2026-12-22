import LinkReferenceDynamicRtti

/-! Itanium class vtables, construction tables and VTTs. GCC groups
the whole family under the complete table. Clang also emits separate
groups and can omit all construction data after inlining. -/
namespace LinkReference.Dynamic.Vtables
open LinkObjects Relr.Elf Relr.Elf.Objects

def complete (name : Name) := (ascii "_ZTV").isPrefixOf name
def construction (name : Name) := (ascii "_ZTC").isPrefixOf name
def vtt (name : Name) := (ascii "_ZTT").isPrefixOf name

def signature (name : Name) := complete name || construction name || vtt name

structure Pointer where
  slot : Nat
  target : Objects.Symbol
  addend : Nat

structure Table where
  name : Name
  sec : Section
  pointers : List Pointer

def read (b : ByteArray) (f : FileInfo) (md : Metadata) (s : Objects.Symbol) : ResultOf Table := do
  let some sec := f.sections[s.sect]? | throw "missing vtable"
  let [r] := tablesFor f sec | throw "expected vtable relocations"
  let h := number b 40 8+64*s.sect
  let label ← nameAt b md.strings (number b h 4)
  need (s.info == 0x21 && (s.other == 0 || (construction s.name && s.other == 2)) &&
    s.value == 0 && s.size == sec.size && s.size != 0 && s.size % 8 == 0 &&
    sec.kind == 1 && sec.flags == 0x203 && number b (h+48) 8 == 8 &&
    (label == ascii ".data.rel.ro." ++ s.name || label == ascii ".data.rel.ro.local." ++ s.name) &&
    r.kind == 4 && (r.flags == 0x200 || r.flags == 0x240) && r.size % 24 == 0 &&
    f.symbols.all (fun a => a.sect != s.sect || a.binding == 0 || a.name == s.name))
    "invalid vtable object"
  let ps : List Pointer ← (List.range (r.size/24)).mapM fun i => do
    let p := r.start + 24*i
    let slot := number b p 8
    need (slot % 8 == 0 && slot+8 ≤ sec.size && number b (sec.start+slot) 8 == 0 &&
      number b (p+8) 4 == 1) "invalid vtable relocation"
    let some target := f.symbols[number b (p+12) 4]? | throw "missing vtable target"
    return ⟨slot,target,number b (p+16) 8⟩
  need (decide (ps.Pairwise fun a b => a.slot < b.slot)) "unordered vtable pointers"
  return ⟨s.name,sec,ps⟩

structure Point where
  start : Nat
  address : Nat
  owner : Int

def points (b : ByteArray) (t : Table) (info : Name) : ResultOf (List Point) := do
  let mut ps : List Point := []
  let mut start := 0
  for p in t.pointers do
    need (p.addend == 0) "unexpected vtable pointer addend"
    if p.target.name == info then
      need (Rtti.localType p.target && start+8 ≤ p.slot) "invalid vtable header"
      let top := LinkLayout.signed64 (number b (t.sec.start+p.slot-8) 8)
      ps := ⟨start,p.slot+8,-top⟩ :: ps
    else
      need (!ps.isEmpty && p.target.kind == 2 && p.target.sect != 0) "invalid virtual function"
    start := p.slot+8
  need (ps.getLast?.any fun p => p.owner == 0) "missing primary vtable"
  return ps.reverse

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

def owner (ts : List Table) (t : Table) : ResultOf Name := do
  if !construction t.name then return t.name.drop 4
  let [root] := ts.filter fun s => complete s.name &&
    (s.name.drop 4).isPrefixOf (t.name.drop 4) | throw "missing construction table owner"
  return root.name.drop 4

def group (f : FileInfo) (ts : List Table) (name : Name) (g : LinkResolve.Group) : ResultOf Unit := do
  let some t := ts.find? (·.name == name) | throw "invalid vtable group signature"
  let root ← owner ts t
  need (g.sections.contains t.sec.index && g.sections.length % 2 == 0) "invalid vtable group"
  for i in List.range (g.sections.length/2) do
    let some u := ts.find? (fun a => g.sections[2*i]? == some a.sec.index)
      | throw "missing grouped vtable"
    let [r] := tablesFor f u.sec | throw "missing vtable relocation member"
    need (g.sections[2*i+1]? == some r.index && (u.name == name ||
      (complete name && (← owner ts u) == root))) "unrelated vtable group member"

def validate (b : ByteArray) (f : FileInfo) (md : Metadata) (ds : List Rtti.Node) :
    ResultOf (List Table) := do
  let ts ← (f.symbols.toList.filter fun s => s.binding != 0 && s.sect != 0 &&
    signature s.name).mapM (read b f md)
  need (decide (ts.map Table.name).Nodup && ts.all fun t =>
    md.object.groups.any fun g => g.sections.contains t.sec.index) "ungrouped or duplicate vtable"
  for t in ts do
    if !complete t.name then continue
    let root := t.name.drop 4
    let info := ascii "_ZTI" ++ root
    let ps ← points b t info
    let layout ← placed b t ps ds ⟨info,[]⟩
    need (ps.all fun p => layout.any (·.2 == p.owner)) "invalid vtable offset to top"
    for c in ts do
      if !construction c.name || (← owner ts c) != root then continue
      let [base] := layout.filter fun (id,off) =>
        let stem := ascii "_ZTC" ++ root ++ ascii (toString off ++ "_")
        stem.isPrefixOf c.name &&
          Rtti.Mangled.constructionBase root (id.name.drop 4) (c.name.drop stem.length)
        | throw "invalid construction vtable name"
      -- Preserve the enclosing identity for a construction table.
      -- Its own virtual edges still select complete-object subobjects.
      let sub ← placed b c (← points b c base.1.name) ds base.1
      need (sub.all fun (id,pos) => layout.lookup id == some (base.2+pos))
        "invalid construction vtable displacement"
  for t in ts do
    if !vtt t.name then continue
    let root := t.name.drop 4
    need (t.pointers.length*8 == t.sec.size && t.pointers.head?.any fun p =>
      p.target.name == ascii "_ZTV" ++ root) "incomplete VTT"
    for p in t.pointers do
      let some u := ts.find? (·.name == p.target.name) | throw "missing VTT target"
      need (!vtt u.name && (← owner ts u) == root && u.sec.index == p.target.sect &&
        u.pointers.any fun q => Rtti.localType q.target && q.slot+8 == p.addend)
        "invalid VTT address point"
  return ts

end LinkReference.Dynamic.Vtables
