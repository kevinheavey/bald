import LinkReferenceScriptPhdrRuntime
import LinkReferenceScriptPhdrAudit
import LinkReferenceFrameAudit

/-! The alternate layout audit first decodes the runtime metadata. Replay
the script with the measured record lengths before checking every tag
against its actual program header, even without section headers. -/
namespace LinkReference.ScriptPhdr.Metadata
open LinkObjects Relr.Dynamic Relr.Elf Frames.Audit

/-- GNU omits the per-thread zero tail from a LOAD's memory extent.
Both conventions must publish the complete TLS template. -/
def omitTbss (x : Span) : Span := {x with output := {x.output with tls := x.tls}}

/-- LLD can reserve file space up to the first TLS section when
the entire template is NOBITS. The extra bytes must stop before
every zero-fill output in this LOAD. -/
def CanPad (xs : List Span) (p : Program) (t : Span) :=
  let h := p.segment
  let a := t.output.pos.v
  h.kind = 1 ∧ t.output.nobits = true ∧ h.vaddr+h.filesz < a ∧
    a+t.output.size ≤ h.vaddr+h.memsz ∧
    ∀ x ∈ xs, x.output.nobits → h.vaddr ≤ x.output.pos.v → a ≤ x.output.pos.v

instance (xs p t) : Decidable (CanPad xs p t) := by unfold CanPad; infer_instance

def padded (xs : List Span) (p : Program) : Program := Id.run do
  let some t := xs.find? Span.tls | return p
  if CanPad xs p t then
    return {p with segment := {p.segment with filesz := t.output.pos.v - p.segment.vaddr}}
  return p

def matchesTable (s : Spec) (xs : List Span) (b : ByteArray) :=
  (table s xs).indexed.all fun (i,p) =>
    matchesAt b false i p || matchesAt b false i (padded xs p)

def audit (s : Spec) (r : Request) (b : ByteArray) (stripped : Bool) : ResultOf Unit := do
  let accepted ← Frames.Audit.audit r b stripped
  let j := Frames.Audit.Script.measured accepted.input.reserved accepted.verified.regions
  need (j.propertyRows.isEmpty && number b 32 8 == 64 && number b 56 2 == s.decls.length)
    "unexpected runtime PHDRS count or offset"
  let (s,xs) ← recover s j b
  need (decide (Assigned s xs)) "invalid runtime PHDRS membership"
  need (matchesTable s xs b || matchesTable s (xs.map omitTbss) b)
    "declared runtime program header mismatch"

end LinkReference.ScriptPhdr.Metadata
