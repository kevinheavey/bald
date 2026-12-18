import Aeneas.Control.Boolean

/-! Negative controls for recovered predicates. Find a valuation that
distinguishes a reversed switch, without changing any of the inputs. -/
open Aeneas.Control.Boolean
namespace Observe

private def names : Expr → List String
  | .input s => [s]
  | .const _ => []
  | .neg e => names e
  | .conj a b | .disj a b | .xor a b => names a ++ names b
  | .branch c a b => names c ++ names a ++ names b

def reverseBranches (graph : Graph) (region : Aeneas.Control.Boolean.Region)
    (pcs : List Nat) : IO Unit := do
  let some tree := project graph region | throw (IO.userError s!"missing gate at bb{region.entry}")
  let vars := (names tree).eraseDups
  for pc in pcs do
    let some (.branch x a b) := graph.edge? pc | throw (IO.userError s!"missing switch at bb{pc}")
    let edge i := if i == pc then some (Edge.branch x b a) else graph.edge? i
    let some changed := project {graph with edge? := edge} region
      | throw (IO.userError s!"lost a projection after reversing bb{pc}")
    unless (List.range (2^vars.length)).any (fun bits =>
      let r := fun s => bits.testBit (vars.idxOf s)
      tree.eval r != changed.eval r) do
      throw (IO.userError s!"gate at bb{region.entry} insensitive to reversed bb{pc}")

end Observe
