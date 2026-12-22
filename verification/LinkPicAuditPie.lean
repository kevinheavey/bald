import LinkPicAudit
import LinkPicPie

/-! Check the file a static PIE runtime would relocate before entering
the requested function. Unlike the reference's bootstrap, that runtime
is external to this contract. The program headers identify the tables.
The input objects and their observed placement determine all targets. -/
namespace LinkReference.Pic.Audit
open LinkObjects LinkPlan LinkLayout Relr.Elf

def PieMapping (j : Job) (b : ByteArray) (x : Placement) (relax : Bool) :=
  Stripped.bounded b ∧ b.size ≤ Relr.Mapping.limit ∧
  number b 24 8 = target x.layout j.start ∧
  (Aligned j x.layout (loads b) ∧ Positioned j x.layout (Packing.ScriptLayout.tableSize b)) ∧
  (∀ h ∈ loads b, h.segment.kind = 2 ∨ Static b.size h j x.layout (Packing.ScriptLayout.tableSize b)) ∧
  (loads b).Pairwise NextLoad ∧
  (∀ p ∈ j.parts, LinkReference.Placement (loads b) p (atId x.layout p.block.id)) ∧
  (∀ k ∈ gotKeys j relax, ∃ h ∈ loads b, Houses (synthetic j 0 ".got" 8 3 8) (x.slot k) h) ∧
  Valid (image j b x relax)

instance (j : Job) (b : ByteArray) (x : Placement) (relax : Bool) :
    Decidable (PieMapping j b x relax) := by
  unfold PieMapping
  infer_instance

def slotWord (j : Job) (x : Placement) (pack : Bool) (k : Key) :=
  wordSpec pack (moving j k) (pointer j x.layout (x.slot k) [] k)

def relativeWords (j : Job) (x : Placement) (relax pack : Bool) : ResultOf Manifest := do
  let body ← bodyWords j x.layout pack
  let slots := (gotKeys j relax).map (slotWord j x pack)
  return (body ++ slots).mergeSort fun a b => decide (a.site ≤ b.site)

def pie (j : Job) (b : ByteArray) (relax pack : Bool) (stripped := false) : ResultOf Placement := do
  need (Stripped.bounded b) "PHDR extent"
  need (j.options.script.isNone && (!stripped || pcOnly j) && decide (Supported j))
    "expected ordinary static PIE layout and recoverable GOT uses"
  PropertyAudit.verify j b stripped 3
  let l ← (if stripped then fromEntry j b relax else fromLabels j [] b relax true)
  let base ← tableBase j b true
  let x := locate j b l base relax
  need (decide (PieMapping j b x relax)) "invalid static PIE program map or contents"
  let fs ← relativeWords j x relax pack
  need (verifyRelative fs b) "inconsistent static PIE relocation table"
  return x

end LinkReference.Pic.Audit
