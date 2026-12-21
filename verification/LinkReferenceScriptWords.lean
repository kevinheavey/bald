import DynScriptPlan

/-! Lower each data directive to a value capture and one private input
of the specified width. The capture sees dot before emitting the input.
The prefix is outside the lexer alphabet for identifiers. -/
namespace LinkReference.Packing.ScriptWords
open Relr.Dynamic

structure Word where
  name : String
  width : Nat
  expr : Script.Tree

def tag := "\x01ld."

def word (i : Nat) (x : Nat × Script.Action) : Option Word :=
  match x.2 with
  | .bytes w t => some ⟨tag ++ toString i ++ "." ++ toString x.1,w,t⟩
  | _ => none

def words (cs : List Script.Command) : List Word :=
  cs.indexed.flatMap fun (i,c) => c.body.indexed.filterMap (word i)

def lower (i : Nat) (x : Nat × Script.Action) : List Script.Action :=
  match word i x with
  | none => [x.2]
  | some w => [.assign w.name w.expr,.select (Script.exactName w.name)]

def commands (cs : List Script.Command) :=
  cs.indexed.map fun (i,c) => {c with body := c.body.indexed.flatMap (lower i)}

/-- A wildcard must not take a generated input before its directive.
Reject collisions and missing, duplicated, or mis-sized contributions. -/
def valid (cs : List Script.Command) (xs : List Merge.Input) :=
  let selectors := Script.selectors cs
  (words cs).all fun w =>
    !(selectors.any (Script.acceptsName w.name)) &&
      match xs.filter fun x => Script.spelling x == w.name with
      | [x] => x.align == 1 && x.kind == 1 && x.size == w.width
      | _ => false

def assign (e : Script.Env) (name : String) (t : Script.Tree) : Option Script.Env := do
  if name.startsWith tag then
    let v ← Script.resolve {e with body := none} t
    return {e with symbols := (name,v)::e.symbols}
  Script.assign e name t

theorem moved {e f : Script.Env} {n : String} {t : Script.Tree} (ok : assign e n t = some f)
    (fit : e.dot < Place.bound) : e.dot ≤ f.dot ∧ f.dot < Place.bound := by
  unfold assign at ok
  split at ok
  · obtain ⟨_,_,ok⟩ := Script.bind_ok.mp ok
    cases ok
    exact ⟨Nat.le_refl _,fit⟩
  exact Script.moved ok fit

end LinkReference.Packing.ScriptWords
