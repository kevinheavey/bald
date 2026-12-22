import LinkReferenceDynamicRuntimeImage

/-! Recover private functions from the loaded index, using the original
unrelocated bytes to distinguish equal-sized frames when necessary.
Ambiguous addresses remain an error. -/
namespace LinkReference.Dynamic.RuntimeCompare
open Relr.Elf
open Relr.Store (File)
open Relr.Dynamic.Mixed (Image)
open Relr.Dynamic.Runtime (Record)
open TlsCompare (initial)

def Subject.handle (x : Subject) :=
  match x.input with
  | .executable y => y.handle
  | .mixed y _ => y.handle

def handleLabel (n : Nat) : RuntimeLabel :=
  ⟨Batch.Handle.name,1,Batch.Handle.label,n,8,false⟩

def pointsToHandle (x : Subject) (a : Anchor) :=
  a.label == Batch.Handle.label && x.handle == some a.offset

/-- The system startup file often gives __dso_handle size zero. Its
definition must be private. When stripped, recover it only from an
unambiguous relocation of a word to its own address. -/
def handleCandidates (o : Image) (syms : List Objects.Symbol) :=
  let ds := syms.filter (·.name == Batch.Handle.name)
  if ds.isEmpty then
    (Relr.Dynamic.Runtime.records o).toOption.toList.flatMap fun rows =>
      rows.filterMap fun r =>
        if r == Record.mk r.offset 8 0 r.offset false then some r.offset else none
  else
    (ds.filter fun d => d.kind == 1 && 0 < d.sect && d.sect < 0xff00 &&
      (d.size == 0 || d.size == 8) && (d.binding == 0 || d.other == 2)).map (·.value)

def namedStorage (x : Subject) (a : Anchor) :=
  [".data",".bss",".rodata"].contains a.label && x.labels.any fun l =>
    l.kind == 1 && l.label == a.label && l.offset == a.offset

def fixedCode (x : Subject) :=
  x.job.fixups.fixed.filter fun r =>
    (r.anchor.label == ".text" && r.operand.branch) ||
    (match r.operand with
     | .load .. | .conditional .. => r.anchor.label == ".text" || r.anchor.label == ".data.rel.ro" || namedStorage x r.anchor
     | .compare .. => pointsToHandle x r.anchor
     | _ => false)

def extent (r : FixedAccess) := (r.offset-r.operand.opcode.length,r.offset+4)

def typeImport (name : Name) : Import :=
  ⟨name,1,Cxx.stdlib,some (Cxx.typeVersion name)⟩

structure TypeUse where
  offset : Nat
  name : Name
  rex : Nat
  modrm : Nat
  whenZero : Option Bool

def TypeUse.encoding (u : TypeUse) :=
  match u.whenZero with
  | none => (GotOperand.load u.rex u.modrm).opcode
  | some z => (GotOperand.conditional u.rex u.modrm z).opcode

def typeUses (x : Subject) := x.job.fixups.indirect.filterMap fun r => do
  let a ← x.job.imports[r.sym-1]?
  guard (0 < r.sym && Cxx.imported a.name && a == typeImport a.name)
  match r.operand with
  | .load rex modrm => return TypeUse.mk r.offset a.name rex modrm none
  | .conditional rex modrm z => return TypeUse.mk r.offset a.name rex modrm (some z)
  | _ => none

/-- The compact startup reader has already applied its PC fields to
the input code. Keep their coordinates when comparing that code with
a linker that can order the original sections differently. -/
def compact (x : Subject) : List LinkLayout.Field :=
  match x.input with
  | .executable e => if e.job.direct.isEmpty then
      e.fields.filter fun f => [.pc32,.plt32,.pc64].contains f.kind
    else []
  | .mixed .. => []

def Subject.movable (x : Subject) :=
  let j := x.job
  let fixed := j.fixups.fixed
  let directs := j.direct.filter (·.source == ".text")
  let positions := directs.map (·.offset) ++ j.calls.map (·.offset) ++
    j.fixups.indirect.map (·.offset) ++ fixed.map (·.offset)
  let extra := (compact x).map fun f => (f.file-x.text,f.file-x.text+f.width)
  extra ++ positions.map (fun p => (p,p+4)) ++ (fixedCode x).map extent ++
    (typeUses x).map (fun u => (u.offset-u.encoding.length,u.offset+4)) ++
    x.privateSites.map (fun u => if u.gd then (u.start,u.stop) else (u.field,u.field+4)) ++
    x.staticSites.map (fun u => (u.start,u.stop)) ++
    x.tls.map (fun u => (u.start,u.stop)) ++ x.imports.map (fun u => (u.start,u.stop))

def Content (x : Subject) (p : Position) (mem : File) (movable : List (Nat × Nat)) :=
  let f := p.label
  ∃ text ∈ (x.job.pieces.find? (·.label == ".text")).toList,
    f.offset+f.size ≤ text.content.length ∧
    ∀ i ∈ List.range f.size, text.content[f.offset+i]? = some (mem (p.address+i)) ∨
      ∃ q ∈ movable, f.offset ≤ q.1 ∧ q.2 ≤ f.offset+f.size ∧ q.1 ≤ f.offset+i ∧ f.offset+i < q.2

def Indexed (x : Subject) (p : Position) (mem : File) (movable : List (Nat × Nat)) :=
  let f := p.label
  ∃ _ ∈ (x.job.pieces.find? (·.label == ".text")).toList,
    f.offset+f.size ≤ x.code.size ∧
    ∀ i ∈ List.range f.size, x.code[f.offset+i]? = some (mem (p.address+i)) ∨
      ∃ q ∈ movable, f.offset ≤ q.1 ∧ q.2 ≤ f.offset+f.size ∧ q.1 ≤ f.offset+i ∧ f.offset+i < q.2

instance (x p mem movable) : Decidable (Indexed x p mem movable) := by
  unfold Indexed
  infer_instance

theorem indexed (x p mem movable) : Indexed x p mem movable ↔ Content x p mem movable := by
  unfold Indexed Content
  rw [x.original]
  unfold Input.textBytes Subject.job
  cases x.input.job.pieces.find? (·.label == ".text") <;> simp

instance (x p mem movable) : Decidable (Content x p mem movable) :=
  decidable_of_iff _ (indexed x p mem movable)

def Body (x : Subject) (p : Position) (mem : File) := Content x p mem x.movable

instance (x p mem) : Decidable (Body x p mem) := by unfold Body; infer_instance

def codeFields (x : Subject) :=
  let regular := x.job.direct.filter fun r => r.source == ".text" && r.label == ".text"
  let n := ((x.job.pieces.find? (·.label == ".text")).map (·.content.length)).getD 0
  let more := (compact x).filterMap fun f =>
    if f.width == 4 && x.text ≤ f.target && f.target < x.text+n && x.text ≤ f.place then
      some (Direct.mk ".text" (f.place-x.text) ".text" (f.target-x.text) f.addend (f.kind == .plt32))
    else none
  regular ++ more

/-- Distinct object files can carry byte-identical local functions of
the same name. Use incoming rel32 fields in uniquely placed callers as
additional evidence. The edge check later certifies every such branch
and the alignment still requires distinct destinations. -/
def incoming (x : Subject) (o : Image) (syms : List Objects.Symbol) (f : RuntimeLabel) :=
  (codeFields x).filterMap fun a => do
    guard ((a.value : Int)+a.addend+4 == f.offset)
    let g ← x.labels.find? fun l => covers l a.offset 4
    let [v] := candidates o syms g | none
    let p := v+(a.offset-g.offset)
    return Relr.Dynamic.PltX86.rip (p+4) (peek 4 (initial o) p)

def matching (x : Subject) (o : Image) (syms : List Objects.Symbol) (f : RuntimeLabel) :=
  -- An inferred extent must be anchored at a unique named definition.
  if f.inferred then candidates o syms f else
  let vs := if f.name == Batch.Handle.name && x.handle == some f.offset then
      handleCandidates o syms else candidates o syms f
  -- GCC and Clang can put the same weak destructor name in groups
  -- with distinct signatures. Both bodies survive, but the static
  -- symbol can name only the winning definition.
  let vs := if vs.isEmpty && f.kind == 2 && x.labels.any (fun g =>
      g.kind == 2 && g.name == f.name && g.size != f.size && !(candidates o syms g).isEmpty)
    then frameAddresses o f.size else vs
  if f.kind == 2 && vs.length > 1 then
    let movable := x.movable
    let equal := vs.filter fun v => decide (Content x ⟨f,v⟩ (initial o) movable)
    if equal.length ≤ 1 then equal else
      let targets := incoming x o syms f
      equal.filter fun v => targets.all (· == v)
  else vs

def position (x : Subject) (o : Image) (syms : List Objects.Symbol) (reference : Bool)
    (f : RuntimeLabel) : Except String Position := do
  if reference then return ⟨f,addr x.layout.spots f.label+f.offset⟩
  let [v] := matching x o syms f | throw s!"missing or ambiguous runtime definition {String.ofList (f.name.map Char.ofNat)}"
  return ⟨f,v⟩

def Exported (o : Image) (e : Export) (v i : Nat) :=
  0 < i ∧ i ∉ o.ver.locals ∧ o.ver.entries[i]? = some e.version ∧ o.size i = e.size ∧
  ∃ d ∈ o.raw[i]?, d.name = e.name ∧ d.info = e.info ∧ d.visibility = e.other ∧
    d.value = v ∧ 0 < d.shndx ∧ d.shndx < 0xff00

instance (o e v i) : Decidable (Exported o e v i) := by unfold Exported; infer_instance

/-- Keep a public entry tied to its dynamic definition. The static
symbol table alone cannot establish an externally callable address. -/
def Position.Published (p : Position) (x : Subject) (o : Image) :=
  x.job.startup.isNone = true → ∀ e ∈ x.job.exports, e.kind = 2 → e.name = p.label.name → e.value = p.label.offset →
    e.size = (if p.label.inferred then 0 else p.label.size) ∧
    ∃ i ∈ List.range o.raw.length, Exported o e p.address i

instance (p : Position) (x o) : Decidable (p.Published x o) := by unfold Position.Published; infer_instance

def Position.Valid (p : Position) (x : Subject) (o : Image) (rs : List Record) (reference : Bool)
    (syms : List Objects.Symbol := symbols o) :=
  p.label ∈ x.labels ∧ p.label.kind = 2 ∧ p.label.label = ".text" ∧
  Code o rs p.address p.label.size ∧ p.Published x o ∧
  (if reference then p.address = x.text+p.label.offset else matching x o syms p.label = [p.address])

instance (p : Position) (x o rs ref syms) : Decidable (p.Valid x o rs ref syms) := by
  unfold Position.Valid
  infer_instance

end LinkReference.Dynamic.RuntimeCompare
