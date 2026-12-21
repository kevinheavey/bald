import LinkReferenceScriptPrograms

/-! Assign the generated TLS template and unwind index to script
headers. These are additional views of the ordinary LOADs. A tag
cannot implicitly add an unrelated data section to either view. -/
namespace LinkReference
open LinkObjects LinkPlan Relr.Dynamic Relr.Elf LinkReference.Runtime

deriving instance DecidableEq for Program

namespace ScriptPhdr.Metadata

def Members (s : Spec) (xs : List Span) (kind : Nat) (select : Span → Bool) :=
  let wanted := (xs.filter select).map Span.output
  (s.decls.filter (·.kind == kind)).length = (!wanted.isEmpty).toNat ∧
    ∀ t ∈ slots s xs, t.2.1.kind = kind →
      Region.members false s.decls t.1 t.2.1 [] (xs.map Span.output) = wanted

instance (s xs kind select) : Decidable (Members s xs kind select) := by
  unfold Members
  infer_instance

def Assigned (s : Spec) (xs : List Span) :=
  Valid s xs ∧ Members s xs 7 Span.tls ∧ Members s xs indexKind Span.index

instance (s xs) : Decidable (Assigned s xs) := by unfold Assigned; infer_instance

def rows (s : Spec) (os : List Packing.OutputSection) := table s (spans s os)

/-- Check the actual program table computed from tag inheritance against
the exact views used by the relocation and frame writers. -/
def Views (s : Spec) (j : Job) (os : List Packing.OutputSection) :=
  Scripted.ValidAt j os ∧ Assigned s (spans s os) ∧
    (rows s os).filter (·.segment.kind == 7) = (Scripted.header os).toList.map Scripted.tlsProgram ∧
    (rows s os).filter (·.segment.kind == indexKind) =
      (ScriptFrames.index os).toList.map ScriptFrames.program

instance (s j os) : Decidable (Views s j os) := by unfold Views; infer_instance

def outputs (s : Spec) (gs : List Packing.Group) :=
  (allocatedFor s gs).flatMap Packing.Region.outputs

def image (s : Spec) (j : Job) (gs : List Packing.Group) (frames : ScriptFrames.Data) :=
  let os := outputs s gs
  Scripted.imageAt j os (rows s os) (size s.decls) (start s) (endOf s (allocatedFor s gs)) frames

def prepare (s : Spec) (x : ScriptFrames.Input) : ResultOf Image := do
  let j := x.job
  need j.propertyRows.isEmpty "GNU properties require a property program header"
  let some src := j.options.script | throw "missing PHDRS script"
  let some p := Packing.ScriptLayout.plan src j (Packing.ScriptLayout.auxiliary j.parts)
    | throw "unsupported runtime script"
  let s := s.locate p
  let os := outputs s p.groups
  need (affordable (start s) (allocatedFor s p.groups) && decide (Views s j os))
    "invalid runtime program header assignment"
  let frames ← ScriptFrames.render os (Scripted.layoutAt j os) x.records
  let out := image s j p.groups frames
  need (out.dir.shnum < 0xff00 && out.dir.size ≤ Relr.Mapping.limit) "runtime image too large"
  return out

def matchesImage (j : Job) (x : Image) (b : ByteArray) :=
  decide (Mapping j x.placement b) && Frames.check x.ranges b

def check (s : Spec) (x : ScriptFrames.Input) (b : ByteArray) : Bool :=
  match prepare s x with
  | .error _ => false
  | .ok im => im.check b && matchesImage x.job im b

def link (s : Spec) (x : ScriptFrames.Input) : ResultOf ByteArray := do
  let im ← prepare s x
  let some b := im.encode | throw "unrepresentable declared runtime layout or relocation"
  need (matchesImage x.job im b) "invalid declared runtime load map or unwind table"
  return b

end ScriptPhdr.Metadata
end LinkReference
