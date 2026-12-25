import SystemExportAsks

/-! The scan of the relocations: the offset of `t` in the GOT and the address of `i` in `.init_array`. -/
namespace SystemExport
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate LinkReference.Equivalence
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
evaluated early_ : ResultOf Unit := SystemLink.early fate atoms
evaluated scanned : ResultOf SystemLink.Plan := SystemLink.Plan.scan fate.options fate.link atoms.toArray
noncomputable def planOf : ResultOf SystemLink.Plan → SystemLink.Plan | .ok p => p | .error _ => {options := o1,link := fate.link,atoms := #[]}
evaluated plan : SystemLink.Plan := planOf scanned
end SystemExport
