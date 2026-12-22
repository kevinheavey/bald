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

def tag := Script.privateTag

/-- The merged property payload has no single source file. It is
claimed only by an explicit property output and a matching selector. -/
def property := tag ++ "property"

def propertyName := property.toList.map Char.toNat

def claimsProperty (c : Script.Command) :=
  c.name == ".note.gnu.property" && c.body.any (Script.acceptsName ".note.gnu.property")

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

def reserve (c : Script.Command) : Bool :=
  (c.body.any fun | .assign "." _ => true | _ => false) &&
    !(c.body.any fun | .bytes .. => true | _ => false)

def storage := tag ++ "bss."

def blank (i : Nat) := storage ++ toString i

/-- GNU associates a top-level ORIGIN expression with the output
at its definition site. ABSOLUTE explicitly cancels the association. -/
def fromRegion : Script.Tree → Bool
  | .call "ORIGIN" _ => true
  | .call "" a => fromRegion a
  | .infixOp "+" a b | .infixOp "-" a b => fromRegion a || fromRegion b
  | _ => false

def location (n : String) := tag ++ "at." ++ n

def remember (c : Script.Command) : List Script.Command :=
  if !c.name.isEmpty && c.name != "." && c.assignment.any fromRegion then
    [{name := location c.name,assignment := some (.atom ".")}]
  else []

/-- A body with no real inputs can reserve storage through dot. Its
private NOBITS input covers the interval already measured by the body.
No such input is generated if a selector matched a real contribution. -/
def commands (cs : List Script.Command) :=
  cs.indexed.flatMap fun (i,c) =>
    let tail : List Script.Action := if reserve c then [.select (Script.exactName (blank i))] else []
    let note := if claimsProperty c then [.select (Script.exactName property)] else []
    remember c ++ [{c with body := c.body.indexed.flatMap (lower i) ++ note ++ tail}]

/-- A wildcard must not take a generated input before its directive.
Reject collisions and missing, duplicated, or mis-sized contributions. -/
def valid (cs : List Script.Command) (xs : List Merge.Input) :=
  let selectors := Script.selectors cs
  (xs.all fun x =>
    let name := Script.spelling x
    !name.startsWith storage || (x.align == 1 && x.kind == 8 && x.flags &&& 7 == 3 &&
      !(selectors.any (Script.acceptsName name)) &&
      cs.indexed.any (fun (i,c) => reserve c && name == blank i))) &&
  (words cs).all fun w =>
    !(selectors.any (Script.acceptsName w.name)) &&
      match xs.filter fun x => Script.spelling x == w.name with
      | [x] => x.align == 1 && x.kind == 1 && x.size == w.width
      | _ => false

def assign (e : Script.Env) (name : String) (t : Script.Tree) : Option Script.Env := do
  if name.startsWith tag then
    let v ← Script.resolve e.forData t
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
