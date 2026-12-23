import LinkReferenceEntities

/-! Verify entry spans, symbol identities and the transformed field list
before using the existing SHF_MERGE image writer or auditor. -/
namespace LinkReference.Entities
open LinkObjects LinkPlan LinkResolve Relr.Elf

def zeroUnit (p : Part) (pos : Nat) :=
  ((p.block.sites.drop pos).take p.stride).all (·.addend == 0)

/-- Check the input boundaries independently of the scan. Each
string starts after a terminator or at offset zero, contains no
earlier terminator and ends in exactly one zero code unit. -/
def UnitSpan (p : Part) (s : Span) : Prop :=
  Sharing.eligible p = true ∧ 0 < p.stride ∧ s.start < s.stop ∧ s.stop ≤ p.size ∧
  s.start % p.stride = 0 ∧ s.length % p.stride = 0 ∧
  if p.flags &&& 32 = 0 then s.length = p.stride
  else (s.start = 0 ∨ zeroUnit p (s.start-p.stride) = true) ∧
    zeroUnit p (s.stop-p.stride) = true ∧
    ∀ i ∈ List.range (s.length/p.stride-1), zeroUnit p (s.start+i*p.stride) = false

instance (p : Part) (s : Span) : Decidable (UnitSpan p s) := by
  unfold UnitSpan
  infer_instance

def divided (es : List Entry) (id : Nat) := es.any fun e => e.owner == id

def Movable (resolve : Resolve) (es : List Entry) (a : Site) : Prop :=
  (divided es a.owner → a.kind = .literal ∧ a.key = none ∧ (find es a.owner a.offset).isSome) ∧
  (a.key.bind resolve).all fun d =>
    a.kind.isSize || !divided es d.sectionId || (destination es a d).isSome

instance (resolve : Resolve) (es : List Entry) (a : Site) : Decidable (Movable resolve es a) := by
  unfold Movable
  infer_instance

/-- The divided job describes the same program. -/
def Divides (j : Job) (es : List Entry) : Prop :=
  let q := lower j es
  let before := oracle j.source.input
  let after := oracle q.source.input
  let original := sites j.source before
  ((q.parts.map (·.block.id)) ++ q.absoluteIds).Nodup ∧
  (∀ e ∈ es, after e.key = some e.defn ∧
    ∃ p ∈ j.parts, e.owner = p.block.id ∧ UnitSpan p e.span) ∧
  (∀ d ∈ (select j.source.input).flatMap Object.defs, after d.key = before d.key) ∧
  (∀ a ∈ original, Movable before es a ∧ a.key.bind after = a.key.bind before) ∧
  sites q.source after = original.map (move before es)

instance (j : Job) (es : List Entry) : Decidable (Divides j es) := by
  unfold Divides
  infer_instance

/-- The writer can also lay it out. -/
def Safe (j : Job) (es : List Entry) : Prop := Supported (lower j es) ∧ Divides j es

instance (j : Job) (es : List Entry) : Decidable (Safe j es) := by
  unfold Safe
  infer_instance

def expand (j : Job) : Option Job :=
  let es := entries j
  if es.isEmpty || !decide (Safe j es) then none else some (lower j es)

def packed (j : Job) := (expand j).getD j

def loadMap (j : Job) := Merge.loadMap (packed j)

/-- Both construction and checking resolve the same physical layout.
Named ranges keep their members together while unrelated constants
can still share storage. A script controls all placement itself. -/
def resolve (r : Request) : ResultOf Job :=
  SectionBounds.run r .ordinary
    (do let p ← Boundaries.resolveWith r loadMap
        return packed p.job)
    (fun p => pure p.job)

def link (r : Request) : ResultOf ByteArray := do
  Merge.write (← resolve r)

def check (r : Request) (b : ByteArray) :=
  match resolve r with
  | .error _ => false
  | .ok j => Merge.validateJob j b

/-- Preserve the original diagnostic if there is no alternative
subdivision. The stripped mode still obtains all addresses from loaded
pointers and never consults the output symbol table. -/
def audit (r : Request) (b : ByteArray) (stripped : Bool) : ResultOf Layout := do
  match SectionBounds.audit r b stripped with
  | .ok l => return l
  | .error reason =>
    need (Stripped.bounded b) reason
    let .ok p := Boundaries.resolve r (some (loads b)) | throw reason
    let some q := expand p.job | throw reason
    let .ok l := Boundaries.locate {p with job := q} b stripped
      | throw "cannot locate all merge entries"
    need (Sharing.accept q l b) "observed bytes or load map do not implement merge entries"
    return l

end LinkReference.Entities
