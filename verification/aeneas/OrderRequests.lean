import ArgsState

/-! The ordering file that a link reads: a symbol list, a call graph, or neither. -/
open Aeneas Aeneas.Std Result
namespace bald_args_state
open ordering
open bald_call_graph_types (CallGraphProfileSort)
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ]

inductive Order where
  | symbols (path : Str)
  | graph (path : Str)

def Order.apply (r : Requests) : Order → Result Requests
  | .symbols path => r.symbols path
  | .graph path => r.call_graph path

def lists (orders : List Order) : List Str := orders.filterMap fun | .symbols path => some path | .graph _ => none
def graphs (orders : List Order) : List Str := orders.filterMap fun | .graph path => some path | .symbols _ => none

private def kept (orders : List Order) : Option OrderFile :=
  match (lists orders).getLast?,(graphs orders).getLast? with
  | some _,some _ => some .Conflict
  | some path,none => some (.Symbols path)
  | none,some path => some (.CallGraph path)
  | none,none => none

private theorem run (orders : List Order) : orders.foldlM Order.apply (none : Requests) = ok (kept orders) := by
  induction orders using List.reverseRecOn with
  | nil => rfl
  | append_singleton orders o ih =>
    rw [List.foldlM_append,ih]
    cases o with
    | symbols path =>
      have l : lists (orders ++ [.symbols path]) = lists orders ++ [path] := by simp [lists]
      have g : graphs (orders ++ [.symbols path]) = graphs orders := by simp [graphs]
      simp only [kept,l,g,List.getLast?_append,List.getLast?_singleton,Option.some_or]
      cases (lists orders).getLast? <;> cases (graphs orders).getLast? <;>
        simp [Order.apply,Requests.symbols,core.convert.IntoFrom.into,alloc.boxed.FromStr.from]
    | graph path =>
      have l : lists (orders ++ [.graph path]) = lists orders := by simp [lists]
      have g : graphs (orders ++ [.graph path]) = graphs orders ++ [path] := by simp [graphs]
      simp only [kept,l,g,List.getLast?_append,List.getLast?_singleton,Option.some_or]
      cases (lists orders).getLast? <;> cases (graphs orders).getLast? <;>
        simp [Order.apply,Requests.call_graph,core.convert.IntoFrom.into,alloc.boxed.FromStr.from]

/-- One request of each kind is a conflict, whatever the paths are and even if profile sorting is off. Otherwise
the last path of the only kind counts, but a call graph is read only for sorting. Afterwards nothing is pending. -/
theorem history (orders : List Order) (sort : CallGraphProfileSort) :
    (do let r ← orders.foldlM Order.apply (none : Requests); Requests.take r sort) =
      ok (match (lists orders).getLast?,(graphs orders).getLast? with
        | some _,some _ => some .Conflict
        | some path,none => some (.Symbols path)
        | none,some path => if sort matches .None then none else some (.CallGraph path)
        | none,none => none,none) := by
  have on : CallGraphProfileSort.enabled sort = ok (!(sort matches .None)) := by
    cases sort <;> simp [CallGraphProfileSort.enabled,core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
      CallGraphProfileSort.Insts.CoreCmpPartialEqCallGraphProfileSort,
      CallGraphProfileSort.Insts.CoreCmpPartialEqCallGraphProfileSort.eq,Discriminant.read_discriminant,
      CallGraphProfileSort.read_discriminant]
  rw [run]
  simp only [bind_ok,bind_tc_ok,Requests.take,core.option.Option.take,kept,on]
  cases (lists orders).getLast? <;> cases (graphs orders).getLast? <;> cases sort <;> simp

#print axioms history
end bald_args_state
