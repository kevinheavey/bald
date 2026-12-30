import WasmWins

/-! A whole selection by the Lean linker, in the terms of the proofs about order. -/
open WasmLink WasmLink.Meaning CoreLink
namespace WasmReplay.CommandLine

/-- The Lean linker made this link of the inputs. `needs` are the names that options ask for. -/
def Links (inputs : List Input) (needs : List String) (l : Link) : Prop :=
  ∃ (multiple : Bool) (pool pool' : Pool Meaning.Task) (work : List (List Meaning.Task)) (s : Loading), shelveAll (#[],[]) inputs = .ok (pool,work) ∧
    Loading.walk.run {multiple := multiple} pool (work.reverse.flatten ++ needs.map .need) = .ok (s,pool') ∧
    l.files = s.files ∧ l.groups = s.groups ∧ (∀ z, l.chosen[z]? = (s.names.getD z {}).row) ∧ Chosen l

end WasmReplay.CommandLine
