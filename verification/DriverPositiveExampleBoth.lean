import DriverPositiveExampleCommand
import DriverPositiveExampleHealth
import SystemExampleWrites
import SparseNumber

/-! Run the same closed proofs twice. In Original, all selection facts
are those of the route witness. In PC, they come from the new read and
selection. Each command produces separate kernel-checked declarations. -/
namespace LinkReference.Equivalence.DriverPositiveExample
open Lean Elab Command
set_option hygiene false in
elab "both_examples" cs:command* "end_examples" : command => do
  for n in [`Original,`PC] do
    let id := mkIdent n
    elabCommand (← `(namespace $id))
    if n == `Original then
      elabCommand (← `(open LinkShared.Run (files one one_is)))
      elabCommand (← `(open SystemExample (inputs)))
      elabCommand (← `(open DriverRouteEvidence.Witness
        (program opens programs covers within informs settles trims fate atoms)))
    for c in cs do elabCommand c
    elabCommand (← `(end $id))
end LinkReference.Equivalence.DriverPositiveExample
