import Aeneas

/-! Tactics for proofs about loops: they need not say the name of a loop, which has a number that changes with the code around it. -/
open Lean Meta Elab Tactic
namespace OpenHead

/-- Whether Aeneas made this function for a loop: the loop itself or, with `body`, one round of it. -/
private def isLoop (body : Bool) (id : Name) : Bool :=
  let named := fun (n : Name) => match n with
    | .str _ s => (s.splitOn "_loop").length > 1
    | _ => false
  match id with
  | .str n "body" => body && named n
  | n => !body && named n

private def openAll (body : Bool) (e : Expr) : MetaM Expr :=
  do Meta.transform (← instantiateMVars e) (pre := fun e => do
    if let .const id _ := e.getAppFn then
      if isLoop body id then
        if let some opened ← delta? e then return .visit opened.headBeta
    return .continue)

/-- Put the definitions of loops in the place of their names. -/
elab "open_loops" : tactic => liftMetaTactic1 fun goal => goal.withContext do goal.change (← openAll false (← goal.getType))
/-- The same for what one round does. -/
elab "open_round" : tactic => liftMetaTactic1 fun goal => goal.withContext do goal.change (← openAll true (← goal.getType))

end OpenHead
