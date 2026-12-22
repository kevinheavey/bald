import LinkReferenceDynamicRuntimeClasses

/-! A compiler can emit a complete vtable, several construction
vtables and a table of address points (VTT). Match each eight-byte
word with its input role before comparing the loaded tables. -/
namespace LinkReference.Dynamic.RuntimeCompare.Unwind
open Relr.Elf
open Relr.Dynamic.Runtime (Record permission)
open Relr.Dynamic.Mixed (Image)
open TlsCompare (initial)

def tables (x : Subject) := x.labels.filter fun f =>
  f.kind == 1 && f.label == ".data.rel.ro" && Vtables.signature f.name

inductive Vword where
  | constant (value : Nat)
  | relative (label : RuntimeLabel) (addend : Nat)
  | symbolic (label : RuntimeLabel) (addend : Nat) (e : Export)

/-- A VTT entry can point one past a table's final word. The address
point follows the class pointer and never starts its own table. -/
def addressPoint (x : Subject) (label : String) (off : Nat) : Option RuntimeLabel := do
  let [t] := (tables x).filter fun f => f.label == label && !Vtables.vtt f.name &&
    f.offset < off && off ≤ f.offset+f.size | none
  return t

def vword (x : Subject) (t : RuntimeLabel) (i : Nat) : Option Vword := do
  let off := t.offset+8*i
  let localRows := x.job.fixups.locals.filter fun r => r.source == t.label && r.offset == off
  let symbols := x.job.pointers.filter fun r => r.source == t.label && r.offset == off
  match localRows, symbols with
  | [], [] =>
    let piece ← x.job.pieces.find? (·.label == t.label)
    guard (off+8 ≤ piece.content.length)
    return .constant (Relr.value ((piece.content.drop off).take 8))
  | [r], [] =>
    let l ← if Vtables.vtt t.name then addressPoint x r.label r.addend
      else x.labels.find? fun f => f.label == r.label && f.offset == r.addend &&
        (if f.label == ".text" then f.kind == 2 else (ascii "_ZTI").isPrefixOf f.name)
    return .relative l (r.addend-l.offset)
  | [], [r] =>
    guard (x.job.imports.length < r.sym)
    let e ← x.job.exports[r.sym-x.job.imports.length-1]?
    let l ← x.labels.find? fun f => f.name == e.name && f.kind == e.kind && f.size == e.size
    return .symbolic l r.addend e
  | _, _ => none

variable {x : Subject} {b : ByteArray} {s : Scan x b}

/-- Hidden construction tables may have no surviving symbol. Each
entry in an identified VTT still carries a relocated address point.
Subtract its original addend and require one unique table address. -/
def constructionSites (s : Scan x b) (syms : List Objects.Symbol) (f : RuntimeLabel) :=
  ((tables x).filter (fun l => Vtables.vtt l.name)).flatMap fun t =>
    (matching x s.obj syms t).flatMap fun start =>
      (List.range (t.size/8)).filterMap fun i => do
        let .relative l a ← vword x t i | none
        guard (l == f)
        let r ← s.rows.find? (·.offset == start+8*i)
        guard (r.kind == 8 && a ≤ r.addend)
        return r.addend-a

def tablePosition (s : Scan x b) (ref : Bool) (f : RuntimeLabel) : Option Position := do
  let syms := symbols s.obj
  if !ref && Vtables.construction f.name && (candidates s.obj syms f).isEmpty then
    let [v] := (constructionSites s syms f).eraseDups | none
    return ⟨f,v⟩
  else (position x s.obj syms ref f).toOption

def Pointee (ds : Classes s) (ref : Bool) (q : Position) :=
  if q.label.kind = 2 then Caller s ref q
  else Located q x s.obj s.rows ref ∧
    (q.label ∈ tables x ∨ ∃ d ∈ ds.nodes, q.label.name = d.name ∧ q.address = d.address)

instance (ds : Classes s) (ref q) : Decidable (Pointee ds ref q) := by
  unfold Pointee
  infer_instance

def Exported (o : Image) (e : Export) (v i : Nat) :=
  0 < i ∧ i ∉ o.ver.locals ∧ o.ver.entries[i]? = some e.version ∧ o.size i = e.size ∧
  ∃ d ∈ o.raw[i]?, d.name = e.name ∧ d.info = e.info ∧ d.visibility = e.other ∧
    d.value = v ∧ 0 < d.shndx ∧ d.shndx < 0xff00

instance (o e v i) : Decidable (Exported o e v i) := by unfold Exported; infer_instance

def Vword.Installed (ds : Classes s) (ref : Bool) (p : Nat) : Vword → Prop
  | .constant v => Mapped s.obj s.rows p 8 ∧ peek 8 (initial s.obj) p = v
  | .relative l a =>
    ∃ q ∈ tablePosition s ref l, q.label = l ∧ Pointee ds ref q ∧
      Record.mk p 8 0 (q.address+a) false ∈ s.rows
  | .symbolic l a e =>
    ∃ q ∈ tablePosition s ref l, q.label = l ∧ Pointee ds ref q ∧
      ∃ r ∈ s.rows, r = Record.mk p 1 r.index a false ∧ Exported s.obj e q.address r.index

instance (ds : Classes s) (ref p w) : Decidable (Vword.Installed ds ref p w) := by
  cases w <;> unfold Vword.Installed <;> infer_instance

def anchors (x : Subject) (r : FixedAccess) :=
  x.labels.filter fun l => l.label == r.anchor.label && l.offset == r.anchor.offset

def classData (l : RuntimeLabel) :=
  l.kind == 1 && l.label == ".data.rel.ro" &&
    (Vtables.signature l.name || (ascii "_ZTI").isPrefixOf l.name)

def InstalledTables (ds : Classes s) (ref : Bool) :=
  (∀ r ∈ fixedCode x, ∀ l ∈ anchors x r, classData l = true →
    anchors x r = [l] ∧ ∃ q ∈ (position x s.obj (symbols s.obj) ref l).toOption,
      q.label = l ∧ tablePosition s ref l = some q ∧ Pointee ds ref q) ∧
  ∀ f ∈ tables x, f.size % 8 = 0 ∧
    ∃ q ∈ tablePosition s ref f, q.label = f ∧
      Located q x s.obj s.rows ref ∧ q.address % 8 = 0 ∧
      ∀ i ∈ List.range (f.size/8), ∃ w ∈ vword x f i,
        Vword.Installed ds ref (q.address+8*i) w

instance (ds : Classes s) (ref) : Decidable (InstalledTables ds ref) := by
  unfold InstalledTables
  infer_instance

end LinkReference.Dynamic.RuntimeCompare.Unwind
