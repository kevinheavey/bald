import LinkReferenceAbsent
import LinkReferenceWeakDynamic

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
def published (j : Job) (b : ByteArray) (s : Edge) (h : Packing.OutputSection) : ResultOf Nat := do
  let f ← readInfoAs 8 2 b
  let some strings := f.sections[sectionNames b]? | throw "missing output section names"
  need (strings.kind == 3 && strings.start + strings.size ≤ b.size) "invalid output section names"
  let header := fun i => number b 40 8 + 64*i
  let parts ← f.sections.toList.filterM fun sec => do
    if sec.flags &&& 2 == 0 then return false
    return (← nameAt b strings (number b (header sec.index) 4)) == s.secName
  let [sym] := f.symbols.toList.filter fun x =>
    x.name == s.name.bytes && (x.binding != 0 || x.other == 1 || x.other == 2 || h.row.array.isSome)
    | throw "missing or ambiguous section boundary"
  -- GNU ld can omit an empty output and attach all its symbols to
  -- another allocated row. Check the address against a live
  -- reference or a separate input label attached to that row.
  if parts.isEmpty && h.row.size == 0 then
    let some host := f.sections[sym.sect]? | throw "missing empty section host"
    need (host.flags &&& 2 != 0 && host.size != 0 &&
      sym.value % max 1 h.row.alignment == 0 && sym.value < 2^47 &&
      (recovered j b (Stripped.known j b) s == some sym.value ||
        h.placed.pieces.any fun piece => piece.part.labels.any fun input =>
          input.name != s.name.bytes && f.symbols.any fun x =>
            x.name == input.name && x.sect == sym.sect && x.value == sym.value && x.size == 0))
      "invalid omitted section boundary"
    return sym.value
  let [row] := parts | throw "missing or split named section"
  let base := number b (header row.index + 16) 8
  let alignment := max 1 (number b (header row.index + 48) 8)
  let expected := OutputTables.allocatedHeader h.row
  need (row.kind == expected.kind && row.flags &&& outputMask == h.row.flags &&
    row.size == h.row.size && maxAlignment % alignment == 0 && base % alignment == 0 &&
    alignment % max 1 h.row.alignment == 0 && (h.row.zeroFill ||
      row.size == 0 || Relr.Mapping.mapRange (segments b) b.size base row.size == some row.start))
    "invalid named section extent"
  need (sym.sect == outputAbs b || sym.sect == row.index) "wrong section for boundary"
  return base

def fromPiece (h : Packing.OutputSection) (known : Addresses) : Option Nat :=
  h.placed.pieces.findSome? fun p => do
    let addr ← known.lookup p.part.block.id
    let bias := p.addr-h.row.addr
    guard (bias ≤ addr)
    return addr-bias

/-- A live reference to either end reveals every member of the
group. Members can in turn contain references to other sections. -/
def discover (j : Job) (b : ByteArray) (read : Addresses → Edge → Option Nat)
    (known : Addresses) (s : Edge) : Addresses := Id.run do
  let some h := (region (.audit b true) j s).toOption | return []
  let some value := read known s | return []
  let bias := if s.stop then h.row.size else 0
  if bias > value then return []
  return (s.atBase h (value-bias)).bases.filter fun a => (known.lookup a.1).isNone

def followGroups (j : Job) (b : ByteArray) (es : List Edge)
    (read : Addresses → Edge → Option Nat) (follow : Addresses → Addresses) :
    Nat → Addresses → Addresses
  | 0, known => known
  | n+1, known =>
    let next := (es.flatMap (discover j b read known)).eraseDups
    if next.isEmpty then known else
    followGroups j b es read follow n (follow (next ++ known))

def evidence (v : View) (j : Job) (es : List Edge) : Addresses :=
  match v with
  | .audit b true =>
    followGroups j b es (recovered j b) (propagate j b (segments b) j.parts.length)
      es.length (Stripped.known j b)
  | _ => []

def baseAt (j : Job) (v : View) (known : Addresses) (s : Edge) (h : Packing.OutputSection) : ResultOf Nat := do
  let .audit b stripped := v | return h.row.addr
  if stripped then
    let some addr := fromPiece h known | throw "no reachable section boundary"
    return addr
  published j b s h

def measure (v : View) (j : Job) (known : Addresses) (s : Edge) : ResultOf Target := do
  let h ← region v j s
  let base ← baseAt j v known s h
  return s.atBase h base

def binding (v : View) (j : Job) (known : Addresses) (s : Edge) : ResultOf Binding := do
  return ⟨s,← measure v j known s⟩

structure Plan where
  supplied : List Binding
  ignored : List Edge
  absent : List Edge
  weakDynamic : Bool
  final : Boundaries.Plan

def Plan.omitted (p : Plan) := p.ignored ++ p.absent

/-- Do not publish a definition for a dead request, an absent weak
boundary or an absent dynamic table. -/
def Plan.shown (p : Plan) : Boundaries.Plan :=
  let j := p.final.job
  let defs := j.options.definitions.filter fun a =>
    !(p.omitted.any fun e => e.name.bytes == a.name.bytes) && !WeakDynamic.omitted p.weakDynamic a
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
  let es := requests r.options i ps
  let absent := Absent.find r.options i ps es
  let dyn := WeakDynamic.missing r.options i
  if es.isEmpty && absent.isEmpty && !dyn then return none
  let enabled := active r i ps es
  let ignored := es.filter fun s => !enabled.any fun e => e.name.bytes == s.name.bytes
  let omitted := ignored ++ absent
  let base := WeakDynamic.supply r dyn
  let first ← Boundaries.resolveWith (supply base omitted (enabled.map trial)) v.loadMap
  let xs ← enabled.mapM (binding v first.job (evidence v first.job enabled))
  let final ← Boundaries.resolveWith (supply base omitted xs) v.loadMap
  let p := Plan.mk xs ignored absent dyn final
  need (decide ((select p.job.source.input).map Object.fileSlot = (select i).map Object.fileSlot))
    "section bounds changed archive selection"
  need (Absent.check v p.absent) "unexpected definition of an absent section boundary"
  need (WeakDynamic.check v dyn) "unexpected definition of _DYNAMIC"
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

def audit (r : Request) (b : ByteArray) (stripped : Bool) :=
  run r (.audit b stripped) (Sharing.audit r b stripped) fun p => do
    let l ← Boundaries.locate p.shown b stripped
    need (Sharing.accept p.job l b) "observed bytes or load map do not implement current source"
    return l

end LinkReference.SectionBounds
