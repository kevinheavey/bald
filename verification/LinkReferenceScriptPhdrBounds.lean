import LinkReferenceScriptPrograms
import LinkReferenceEntityLink
import LinkReferenceSectionBounds

/-! Resolve linker-defined names against the declared program headers. -/
namespace LinkReference.ScriptPhdr
open LinkObjects LinkPlan Relr.Elf

/-- Assignments, generated data and final relocations must all
observe the same mapping of the ELF header and section boundaries. -/
def ordinary (draft : Option Draft) (r : Request) (view : SectionBounds.View) : ResultOf Job := do
  let v ← match draft,view with
    | some d,.ordinary => do
      let spec ← describe d r.options
      pure (SectionBounds.View.declared fun j =>
        let s := spec.locate (Packing.design j)
        table s (packed s j))
    | none,.ordinary => return ← Entities.resolve r
    | _,_ => pure view
  SectionBounds.run r v ((·.job) <$> Boundaries.resolveWith r v.loadMap) (fun p => pure p.job)

end LinkReference.ScriptPhdr
