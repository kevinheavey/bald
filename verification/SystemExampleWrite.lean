import SystemExampleImage
import SparseFile

/-! The loaded part of the file, as pieces over zeros. -/
namespace SystemExample
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate LinkShared LinkShared.Run LinkReference.Equivalence
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
reach body directory fileHeader segmentTable from SystemLinkWrite in SystemLink.Image
theorem empty_file (x : SystemLink.Image) : (⟨Array.replicate x.layout.fileEnd 0⟩ : ByteArray) = SparseFile.paint x.layout.fileEnd [] := SparseFile.blank _
open Lean Elab Command Term Meta in
/-- `sparse_writer x` defines `x` as the writer of the loaded part, which starts from a sparse file, and `x_is` says so. -/
elab "sparse_writer " id:ident : command => liftTermElabM do
  let name := (← getCurrNamespace) ++ id.getId
  withLocalDeclD `x (mkConst ``SystemLink.Image) fun x => do
    let f := mkPrivateNameCore `SystemLinkWrite `SystemLink.Image.body
    let e := mkApp (mkConst f) x
    let e' := (← Meta.deltaExpand e (· == f)).headBeta
    let ctx ← Simp.mkContext (config := {}) (simpTheorems := #[← ({} : SimpTheorems).addConst ``empty_file]) (congrTheorems := ← getSimpCongrTheorems)
    let (r,_) ← Meta.simp e' ctx
    let v ← mkLambdaFVars #[x] r.expr
    addDecl (.defnDecl {name,levelParams := [],type := ← inferType v,value := v,hints := .abbrev,safety := .safe})
    enableRealizationsForConst name
    let p ← mkLambdaFVars #[x] (← mkExpectedTypeHint (← r.getProof) (← mkEq e r.expr))
    let t ← mkForallFVars #[x] (← mkEq e (mkApp (mkConst name) x))
    addDecl (.thmDecl {name := name.appendAfter "_is",levelParams := [],type := t,value := p})
sparse_writer filled
noncomputable def image : SystemLink.Image := match built with | .ok x => x | .error _ => {plan := plan,tables := default,layout := default,callAt := {},resolverAt := {},copyOffsets := #[]}
evaluated loaded : ResultOf ByteArray := filled image
noncomputable def bytesOf : ResultOf ByteArray → ByteArray | .ok b => b | .error _ => .empty
evaluated inner : ByteArray := bytesOf loaded
end SystemExample
