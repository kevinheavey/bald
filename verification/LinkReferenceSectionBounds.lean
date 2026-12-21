import LinkReferenceSectionNames

/-! Determine section bounds from the producer's output groups. A
different producer may move a whole group, preserving its geometry.
Recover such a move from the section directory or a relocated pointer. -/
namespace LinkReference.SectionBounds
open LinkObjects LinkPlan LinkResolve Relr.Elf Relr.Elf.Objects LinkObjects.Hints

/-- A size field supplies no evidence of an endpoint. -/
def recovered (j : Job) (b : ByteArray) (known : Addresses) (s : Edge) : Option Nat := do
  let ps := segments b
  (sites j.source (oracle j.source.input)).findSome? fun a => do
    guard (a.key == some (key s.name.bytes))
    let owner ← known.lookup a.owner
    recover b ps a owner 0

/-- Recover the address from the named section independently of
the symbol value. A section-relative endpoint must name that row. -/
def published (b : ByteArray) (s : Edge) (h : Packing.OutputSection) : ResultOf Nat := do
  let f ← readInfoAs 8 2 b
  let some strings := f.sections[number b 62 2]? | throw "missing output section names"
  need (strings.kind == 3 && strings.start + strings.size ≤ b.size) "invalid output section names"
  let header := fun i => number b 40 8 + 64*i
  let parts ← f.sections.toList.filterM fun sec => do
    if sec.flags &&& 2 == 0 then return false
    return (← nameAt b strings (number b (header sec.index) 4)) == s.secName
  let [row] := parts | throw "missing or split named section"
  let base := number b (header row.index + 16) 8
  let alignment := max 1 (number b (header row.index + 48) 8)
  let expected := OutputTables.allocatedHeader h.row
  need (row.kind == expected.kind && row.flags &&& 7 == h.row.flags &&
    row.size == h.row.size && maxAlignment % alignment == 0 && base % alignment == 0 &&
    alignment % max 1 h.row.alignment == 0 && (h.row.zeroFill ||
      Relr.Mapping.mapRange (segments b) b.size base row.size == some row.start))
    "invalid named section extent"
  let [sym] := f.symbols.toList.filter fun x =>
    x.name == s.name.bytes && (x.binding != 0 || x.other == 2 || h.row.array.isSome)
    | throw "missing or ambiguous section boundary"
  need (sym.sect == shnAbs || sym.sect == row.index) "wrong section for boundary"
  return base

def fromPiece (h : Packing.OutputSection) (known : Addresses) : Option Nat :=
  h.placed.pieces.findSome? fun p => do
    let addr ← known.lookup p.part.block.id
    let bias := p.addr-h.row.addr
    guard (bias ≤ addr)
    return addr-bias

/-- A live reference to either end reveals every member of the
group. Members can in turn contain references to other sections. -/
def discover (j : Job) (b : ByteArray) (known : Addresses) (s : Edge) : Addresses := Id.run do
  let some h := (region .ordinary j s).toOption | return []
  let some value := recovered j b known s | return []
  let bias := if s.stop then h.row.size else 0
  if bias > value then return []
  return (s.atBase h (value-bias)).bases.filter fun a => (known.lookup a.1).isNone

def followGroups (j : Job) (b : ByteArray) (es : List Edge) : Nat → Addresses → Addresses
  | 0, known => known
  | n+1, known =>
    let next := (es.flatMap (discover j b known)).eraseDups
    if next.isEmpty then known else
    followGroups j b es n (propagate j b (segments b) j.parts.length (next ++ known))

def evidence (v : View) (j : Job) (es : List Edge) : Addresses :=
  match v with
  | .audit b true => followGroups j b es es.length (Stripped.known j b)
  | _ => []

def baseAt (v : View) (known : Addresses) (s : Edge) (h : Packing.OutputSection) : ResultOf Nat := do
  let .audit b stripped := v | return h.row.addr
  if stripped then
    let some addr := fromPiece h known | throw "no reachable section boundary"
    return addr
  published b s h

def measure (v : View) (j : Job) (known : Addresses) (s : Edge) : ResultOf Target := do
  let h ← region v j s
  let base ← baseAt v known s h
  return s.atBase h base

def binding (v : View) (j : Job) (known : Addresses) (s : Edge) : ResultOf Binding := do
  return ⟨s,← measure v j known s⟩

structure Plan where
  supplied : List Binding
  ignored : List Edge
  final : Boundaries.Plan

/-- Resolve strong declarations even in dead code. Omit those stand-ins
from the directory and require every live site to be independent of them. -/
def Plan.shown (p : Plan) : Boundaries.Plan :=
  let j := p.final.job
  let defs := j.options.definitions.filter fun a => !p.ignored.any fun e => e.name.bytes == a.name.bytes
  { p.final with job := {j with options := {j.options with definitions := defs}} }

def Plan.job (p : Plan) := p.shown.job

def checkable : View → Bool
  | .audit b _ => Stripped.bounded b
  | _ => true

def Stable (p : Plan) (v : View) :=
  let j := p.job
  let known := evidence v j (p.supplied.map Binding.edge)
  (j.options.hints.map Prod.fst).Nodup ∧
  (∀ e ∈ p.ignored, e.used j = false) ∧
  (∀ x ∈ p.supplied, x.edge.used j = true ∧
    (measure v j known x.edge).toOption = some x.target) ∧ Supported j

instance (p : Plan) (v : View) : Decidable (Stable p v) := by
  unfold Stable
  infer_instance

/-- The provisional zero values only root selected inputs. The final
pass must select the same files and produce exactly the same extents.
Both ends of a section must supply the same contribution addresses. -/
def provide (r : Request) (v : View) : ResultOf (Option Plan) := do
  if !checkable v then return none
  let .ok ms := r.members | return none
  let .ok (i,ps,_) := decodeWith r.regular ms r.options .reference | return none
  let es := requests i ps
  if es.isEmpty then return none
  let enabled := active r i ps es
  let ignored := es.filter fun s => !enabled.any fun e => e.name.bytes == s.name.bytes
  let first ← Boundaries.resolveWith (supply r ignored (enabled.map trial)) v.loadMap
  let xs ← enabled.mapM (binding v first.job (evidence v first.job enabled))
  let final ← Boundaries.resolveWith (supply r ignored xs) v.loadMap
  let p := Plan.mk xs ignored final
  need (decide ((select p.job.source.input).map Object.fileSlot = (select i).map Object.fileSlot))
    "section bounds changed archive selection"
  need (decide (Stable p v)) "unstable section bounds"
  return some p

/-- Preserve the ordinary path, including its diagnostics. A second
resolution is needed only after a failure with an outstanding request. -/
def run (r : Request) (v : View) (initial : ResultOf α) (fallback : Plan → ResultOf α) :
    ResultOf α := do
  match initial with
  | .ok x => return x
  | .error e =>
    let some p ← provide r v | throw e
    fallback p

def write (pool : Bool) (j : Job) : ResultOf ByteArray := do
  if pool then return ← Merge.write j
  let some b := build j | throw "unrepresentable layout or relocation"
  return b

def validateJob (pool : Bool) (j : Job) (b : ByteArray) :=
  if pool then Merge.validateJob j b else validate j b

def link (r : Request) (pool : Bool) :=
  run r (if pool then .pooled else .ordinary)
    (if pool then Merge.link r else Boundaries.link r) (fun p => write pool p.job)

def check (r : Request) (pool : Bool) (b : ByteArray) : Bool :=
  let normal := if pool then Merge.check r b else Boundaries.check r b
  (run r (if pool then .pooled else .ordinary) (need normal "invalid image")
    (fun p => need (validateJob pool p.job b) "invalid image")).toOption.isSome

def audit (r : Request) (b : ByteArray) (stripped : Bool) :=
  run r (.audit b stripped) (Sharing.audit r b stripped) fun p => do
    let l ← Boundaries.locate p.shown b stripped
    need (Sharing.accept p.job l b) "observed bytes or load map do not implement current source"
    return l

end LinkReference.SectionBounds
