import Evaluate

/-! `run_def` with several equations, for a run with more than one call that the kernel can't make. -/
open Lean Meta Elab Aeneas Aeneas.Std
namespace Evaluate

/-- `run_def t : f x using a, b` uses all these equations, and otherwise does what `run_def` does. -/
syntax (docComment)? "run_def " ident " : " term " using " term "," term,+ : command
elab_rules : command
  | `($[$doc]? run_def $title : $t using $first, $more,*) => Command.liftTermElabM do
  let m ← instantiateMVars (← Term.elabTermAndSynthesize t none)
  let rules ← (first :: more.getElems.toList).mapM fun given => do
    let p ← instantiateMVars (← Term.elabTermAndSynthesize given none)
    let some (_,call,gives) := (← instantiateMVars (← inferType p)).eq? | throwError "no equation:{indentExpr p}"
    let some f := call.getAppFn.constName? | throwError "no function in front:{indentExpr call}"
    return (f,call,gives,p)
  have := ← Run.new rules
  let goal ← mkFreshExprMVar (mkConst ``True)
  let ((v,p),_) ← withTheReader Core.Context (fun c => {c with maxHeartbeats := 0}) <| (result (← sizes) m).run {elaborator := .anonymous} |>.run {goals := [goal.mvarId!]}
  unless v.isAppOf ``Result.ok do throwError "This does not return:{indentExpr v}"
  let full := (← getCurrNamespace) ++ title.getId
  addAndCompile <| .defnDecl {«name» := full, levelParams := [], type := ← inferType v.appArg!, value := v.appArg!, hints := .abbrev, safety := .safe}
  addDecl <| .thmDecl {«name» := full.appendAfter "_run", levelParams := [], type := ← mkEq m (← mkAppM ``Result.ok #[mkConst full]), value := p}
  if let some doc := doc then addDocString full (mkNullNode) doc
  Term.addTermInfo' title (mkConst full) (isBinder := true)

end Evaluate
