import LinkReferenceScriptPhdrPacking
import LinkReferenceScriptVacant
import LinkReferenceRuntimeImage
import LinkReferenceScriptLoads

/-! Build declared PT_LOADs from the same packed outputs that supply
relocation bases and section rows. A tag can split a run at a page
boundary. It cannot authorize weaker permissions or turn BSS into data. -/
namespace LinkReference.ScriptPhdr
open LinkObjects LinkPlan LinkResolve Relr.Dynamic Relr.Elf Relr.Mapping

structure Span where
  output : Region.Output
  perm : Nat
  requested : Option Nat
  tls : Bool
  index : Bool
  note : Bool
  property : Bool
  payload : Nat

def span (s : Spec) (g : Packing.Group) (addr file stop : Nat) : Span :=
  ⟨{name := name g,tags := tags s g,pos := ⟨addr,file,g.load.getD addr⟩,
    size := stop-addr,align := g.align,nobits := g.zero},g.perm,g.load,
    isTls g.first.flags,Packing.ScriptLayout.frameIndex g.first,noteOutput g,
    g.first.name == Packing.ScriptWords.propertyName,
    if noteOutput g then (g.parts.map Part.size).sum else 0⟩

def spans (s : Spec) (os : List Packing.OutputSection) := os.map fun x =>
  span s x.placed.group x.placed.addr x.file x.placed.stop

def packed (s : Spec) (j : Job) := spans s (rows s j)

def headers (s : Spec) (xs : List Span) :=
  declaredHeaders s (xs.map Span.output)

def program (h : Region.Header) : Program :=
  if h.kind == stackKind then Program.linear ⟨stackKind,0,0,0,0⟩ h.flags 8
  else
    let f := if h.kind == 7 && h.bytes == 0 then h.v % h.align else h.f
    ⟨⟨h.kind,f,h.v,h.bytes,h.mem⟩,h.flags,h.align,h.p⟩

def table (s : Spec) (xs : List Span) := (headers s xs).map program

def Covers (h : Region.Header) (x : Span) : Prop :=
  let o := x.output
  h.kind = 1 ∧ h.flags = x.perm ∧ h.p + h.mem ≤ 2^64 ∧ h.v ≤ o.pos.v ∧
    o.pos.v + o.size ≤ h.v + h.mem ∧
    (∀ a ∈ x.requested, h.p + o.pos.v = a + h.v) ∧
    if o.nobits then h.v + h.bytes ≤ o.pos.v ∧ (program h).ZeroAt o.pos.v o.size
    else o.pos.v + o.size ≤ h.v + h.bytes ∧ o.pos.f = h.f + (o.pos.v - h.v)

instance (h : Region.Header) (x : Span) : Decidable (Covers h x) := by
  unfold Covers
  infer_instance

def slots (s : Spec) (xs : List Span) := (s.decls.zip (headers s xs)).indexed

/-- Use the region interpreter's inherited names and membership test.
Check the whole output, including leading, interior and final padding. -/
def Named (s : Spec) (xs : List Span) : Prop :=
  ∀ x ∈ xs, ∃ slot ∈ slots s xs,
    x.output ∈ Region.members false s.decls slot.1 slot.2.1 [] (xs.map Span.output) ∧
    Covers slot.2.2 x

/-- Resolve inheritance once per declaration and share its member
list across all output checks. -/
def covered (s : Spec) (xs : List Span) :=
  let outputs := xs.map Span.output
  let groups := (slots s xs).map fun slot =>
    (Region.members false s.decls slot.1 slot.2.1 [] outputs,slot.2.2)
  xs.all fun x => groups.any fun g => decide (x.output ∈ g.1 ∧ Covers g.2 x)

theorem covered_iff (s : Spec) (xs : List Span) : covered s xs ↔ Named s xs := by
  simp [covered,Named,List.all_eq_true,List.any_eq_true]

instance (s : Spec) (xs : List Span) : Decidable (Named s xs) :=
  decidable_of_iff (covered s xs) (covered_iff s xs)

/-- A vacant LOAD cannot carry storage, a live output or the header
table. Require a page boundary even when both lengths are zero. -/
def Vacant (s : Spec) (xs : List Span) (i : Nat) (d : Region.Decl) (h : Region.Header) :=
  d.fileHdr = false ∧ d.table = false ∧ h.mem = 0 ∧ h.bytes = 0 ∧ h.f = 0 ∧ h.v % page = 0 ∧
    Region.members false s.decls i d [] (xs.map Span.output) = []

instance (s xs i d h) : Decidable (Vacant s xs i d h) := by unfold Vacant; infer_instance

/-- A NOTE describes initialized, read-only cells at precisely the file
coordinates of its LOAD. A property gets an exact eight-byte aligned
view of its own. Ordinary four-byte notes may share a contiguous view. -/
def NoteView (kind : Nat) (x : Span) (h : Region.Header) : Prop :=
  let o := x.output
  x.note = true ∧ o.nobits = false ∧ x.perm = 4 ∧ o.size = x.payload ∧
    h.kind = kind ∧ h.flags = 4 ∧ h.bytes = h.mem ∧ h.v ≤ o.pos.v ∧
    o.pos.v + o.size ≤ h.v + h.mem ∧ o.pos.f = h.f + (o.pos.v-h.v) ∧
    o.pos.lma = h.p + (o.pos.v-h.v) ∧ h.align = o.align ∧
    h.f % h.align = 0 ∧ h.v % h.align = 0 ∧
    if x.property then
      o.name = ".note.gnu.property" ∧ h.align = 8 ∧ h.bytes = o.size ∧ h.v = o.pos.v
    else kind = 4 ∧ h.align = 4 ∧ o.name ≠ ".note.gnu.property"

instance (k x h) : Decidable (NoteView k x h) := by unfold NoteView; infer_instance

def HasNote (s : Spec) (xs : List Span) (kind : Nat) (x : Span) : Prop :=
  ∃ slot ∈ slots s xs, slot.2.1.kind = kind ∧
    x.output ∈ Region.members false s.decls slot.1 slot.2.1 [] (xs.map Span.output) ∧
    NoteView kind x slot.2.2

instance (s xs k x) : Decidable (HasNote s xs k x) := by unfold HasNote; infer_instance

/-- Check coverage in both directions. An inherited tag cannot silently
include another output or a gap between note records. -/
def Notes (s : Spec) (xs : List Span) : Prop :=
  (∀ x ∈ xs, x.note = true → HasNote s xs 4 x ∧
    (x.property = true → HasNote s xs propertyKind x)) ∧
  ∀ slot ∈ slots s xs, let d := slot.2.1; let h := slot.2.2
    noteKind d.kind = true →
      let os := Region.members false s.decls slot.1 d [] (xs.map Span.output)
      0 < h.bytes ∧ h.bytes = (os.map Region.Output.size).sum ∧
      ∀ o ∈ os, ∃ x ∈ xs, x.output = o ∧ NoteView d.kind x h

instance (s xs) : Decidable (Notes s xs) := by unfold Notes; infer_instance

def Valid (s : Spec) (xs : List Span) : Prop :=
  Named s xs ∧ Notes s xs ∧
  ∀ slot ∈ slots s xs, let d := slot.2.1; let h := slot.2.2
    d.kind = h.kind ∧ d.flags = h.flags ∧
    (d.kind = 1 → (0 < h.mem ∨ Vacant s xs slot.1 d h) ∧ (∀ p ∈ d.addr, h.p = p) ∧
      (d.fileHdr → h.f = 0 ∧ size s.decls ≤ h.bytes))

instance (s : Spec) (xs : List Span) : Decidable (Valid s xs) := by
  unfold Valid
  infer_instance

/-- Use the declared runs for the directory and every relocation base.
The program table is constructed directly before encoding, without
rewriting a previously linked ELF. -/
def image (s : Spec) (j : Job) (ps : List Program) (machine flags : Nat) : Runtime.Image :=
  let t := tables s j
  let count := t.count
  let hdr := elfHeader t.osabi (target (placement s j) j.start) ps.length t.shoff count 2 machine flags
  let ph := ps.indexed.flatMap fun (i,d) => programCells (64+i*56) d
  let fill := ScriptFill.padding (rows s j) (placed s j) machine
  let dir := Directory.mk (start s) t.start t.shoff count (hdr ++ ph) t.cells fill
  ⟨j.source,placement s j,dir,[]⟩

/-- The private input contains one literal per byte of the merged GNU
note, with no fixups that can alter the payload during emission. -/
def PropertyPayload (j : Job) (xs : List Span) : Prop :=
  let ps := j.parts.filter (·.name == Packing.ScriptWords.propertyName)
  let os := xs.filter (·.property)
  if j.propertyRows.isEmpty then ps = [] ∧ os = []
  else
    (os.map (·.output.size)) = [j.propertyBytes.length] ∧
    ∃ p ∈ ps, ps.length = 1 ∧ p.size = j.propertyBytes.length ∧
      p.block.sites = j.propertyBytes.indexed.map fun (i,v) =>
        ⟨p.block.id,i,.literal,none,v,false⟩

instance (j xs) : Decidable (PropertyPayload j xs) := by
  unfold PropertyPayload
  dsimp only
  infer_instance

def prepare (s : Spec) (j : Job) (machine flags : Nat) : ResultOf Runtime.Image := do
  let xs := packed s j
  need (decide (PropertyPayload j xs)) "GNU properties require a property program header"
  need (affordable (start s) (allocatedFor s (Packing.design j).groups) &&
    (rows s j).all fun r => r.placed.group.requested == some r.placed.addr)
    "invalid declared load map"
  need (decide (Valid s xs)) "invalid PHDRS assignment or output permissions"
  return image s j (table s xs) machine flags

def check (s : Spec) (j : Job) (machine flags : Nat) (b : ByteArray) : Bool :=
  match prepare s j machine flags with
  | .error _ => false
  | .ok x => x.check b && decide (Mapping j (placement s j) b machine)

def link (s : Spec) (j : Job) (machine flags : Nat) : ResultOf ByteArray := do
  let x ← prepare s j machine flags
  let some b := x.encode | throw "unrepresentable declared load or relocation"
  need (decide (Mapping j (placement s j) b machine)) "invalid declared load map"
  return b

end LinkReference.ScriptPhdr
