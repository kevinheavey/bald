import Aeneas.Control.Data

/-! Evaluate straight-line fragments from the extracted commit and
staging graphs. Each branch target and discriminant is checked. Every
surviving statement must have an interpretation. Ordinary drops are
outside the projection, including resource and unwind behavior. -/
namespace LinkPatch.Mutation
open Aeneas.Control

structure Code where
  ctrl : Program
  data : Data.Table

variable {α : Type} [DecidableEq α]
abbrev Env (α : Type) := List (String × α)

structure Machine (α : Type) where
  eval : Env α → Data.Rhs → Option α
  record : α → Bool

structure State (α : Type) where
  env : Env α
  events : List α := []

def State.check (s : State α) (bindings : Env α) (events : List α := []) : Option Unit := do
  guard (s.events.reverse = events)
  guard (bindings.all fun (p,v) => s.env.lookup p == some v)

def takeAs (actual : Option α) (expected result : α) : Option α := do
  guard (actual = some expected)
  return result

/-- Only borrow a register itself, with the same register supplying
the metadata for a slice borrow. Reject indexed and offset expressions
unless the individual machine explicitly handles them. -/
def borrowed (s : String) : Option String := do
  let tail ← match s.toList with
    | '&'::'t'::'w'::'o'::'-'::'p'::'h'::'a'::'s'::'e'::'-'::'m'::'u'::'t'::' '::xs
    | '&'::'m'::'u'::'t'::' '::xs
    | '&'::xs => some xs
    | _ => none
  let (deref,reg) := match tail with
    | '('::'*'::xs => (true,xs)
    | xs => (false,xs)
  let '_' :: digits := reg | none
  let n := digits.takeWhile Char.isDigit
  guard (!n.isEmpty)
  let src := String.ofList ('_'::n)
  let suffix := String.ofList (digits.drop n.length)
  if deref then
    guard (suffix == ")" || suffix == ") with_metadata(read " ++ src ++ ".metadata)")
  else guard suffix.isEmpty
  return src

/-- The register that an unsizing coercion moves. The coercion only adds
the vtable, so the closure behind the reference stays the same. -/
def unsized (s : String) : Option String := do
  guard (s.startsWith "unsize_cast<&")
  let ')'::xs := s.toList.reverse | none
  let n := xs.takeWhile Char.isDigit
  guard (!n.isEmpty)
  let '_'::' '::'e'::'v'::'o'::'m'::'('::'>'::_ := xs.drop n.length | none
  return String.ofList ('_'::n.reverse)

/- Reject non-local destinations unless a specific projection validates
the pointed-to write and supplies its event. -/
omit [DecidableEq α] in
private def assign (m : Machine α) (store : Env α → String → α → Option α)
    (s : State α) (w : Data.Write) : Option (State α) := do
  let v ← m.eval s.env w.value
  let '_' :: digits := w.place.toList | do
    let .use _ := w.value | none
    let event ← store s.env w.place v
    return {s with events := event :: s.events}
  guard (!digits.isEmpty && digits.all Char.isDigit)
  let events := match w.value with
    | .call .. => if m.record v then v::s.events else s.events
    | _ => s.events
  return ⟨(w.place,v) :: s.env,events⟩

private def conforms : List Op → List Data.Write → Bool
  | [],[] => true
  | .drop _::ops,ws => conforms ops ws
  | .call p _::ops,w::ws =>
    match w.value with
    | .call .. => p == w.place && conforms ops ws
    | _ => false
  | .assign p _::ops,w::ws =>
    match w.value with
    | .call .. | .indirect .. => false
    | _ => p == w.place && conforms ops ws
  | _,_ => false

omit [DecidableEq α] in
def Machine.path (m : Machine α) (c : Code) (start : State α)
    (lo hi : Nat) (exit : Exit) (store : Env α → String → α → Option α := fun _ _ _ => none) :
    Option (State α) := do
  guard (lo ≤ hi)
  let mut s := start
  for pc in [lo:hi+1] do
    let some b ← c.ctrl[pc]? | none
    let row ← c.data.row? pc
    guard (b.exit = if pc = hi then exit else .jump (pc+1))
    guard (conforms b.ops row)
    s ← row.foldlM (assign m store) s
  return s

def branch (place : String) (yes no : Nat) :=
  Exit.switch (.value ("move " ++ place)) [("true",yes),("false",no)] none

def casesOf (place : String) (empty more : Nat) :=
  Exit.switch (.variant place)
    [("core::option::Option::None",empty),("core::option::Option::Some",more)] none

def checked (place : String) (ok error : Nat) :=
  Exit.switch (.variant place)
    [("core::ops::control_flow::ControlFlow::Continue",ok),
     ("core::ops::control_flow::ControlFlow::Break",error)] none

def present (place : String) (yes no : Nat) :=
  Exit.switch (.variant place) [("core::option::Option::Some",yes)] (some no)

end LinkPatch.Mutation
