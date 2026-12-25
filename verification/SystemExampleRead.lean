import SystemExampleOpen

/-! What the detailed linker reads in the first object. -/
namespace SystemExample
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate LinkShared LinkShared.Run
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
open Lean Elab Command Term Meta in
/-- `plain_reader x` defines `x` as what the linker reads in an object, without a hash map for the relocations, and `x_is` says so. -/
elab "plain_reader " x:ident : command => liftTermElabM do
  let name := (← getCurrNamespace) ++ x.getId
  withLocalDeclD `name (mkConst ``String) fun n => withLocalDeclD `b (mkConst ``ByteArray) fun b => do
    let e ← mkAppM ``SystemLink.ObjectFile.read #[n,b]
    let ds := [``SystemLink.ObjectFile.read,``SystemLink.ObjectFile.decode,``SystemLink.readSection]
    let e' := (← Meta.deltaExpand e ds.contains).headBeta
    let ctx ← Simp.mkContext (config := {}) (simpTheorems := #[← ({} : SimpTheorems).addConst ``tables_plain]) (congrTheorems := ← getSimpCongrTheorems)
    let (r,_) ← Meta.simp e' ctx
    let v ← mkLambdaFVars #[n,b] r.expr
    addDecl (.defnDecl {name,levelParams := [],type := ← inferType v,value := v,hints := .abbrev,safety := .safe})
    let p ← mkLambdaFVars #[n,b] (← mkExpectedTypeHint (← r.getProof) (← mkEq e r.expr))
    let t ← mkForallFVars #[n,b] (← mkEq e (mkAppN (mkConst name) #[n,b]))
    addDecl (.thmDecl {name := name.appendAfter "_is",levelParams := [],type := t,value := p})
plain_reader plain
computed a0 : SystemLink.ObjectFile := obj (plain "a.o" first)
noncomputable def a : SystemLink.ObjectFile := {a0 with bytes := one}
theorem read_a : SystemLink.ObjectFile.read "a.o" first = .ok a := (plain_is "a.o" first).trans (by unfold a; rw [one_is]; kernel_rfl)
end SystemExample
