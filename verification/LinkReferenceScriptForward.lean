import LinkReferenceSpacing

/-! Recover forward references without inventing a zero address for an
unresolved name. Discovery is bounded. A successful result must survive
an ordinary strict execution using its own definitions and section rows. -/
namespace LinkReference.Packing
open LinkObjects Relr.Dynamic

structure Plan (ps : List Part) where
  groups : List Group
  perm : (groups.flatMap Group.parts).Perm ps
  symbols : ScriptLayout.Bindings
  sections : List (String × Script.Section)

namespace ScriptLayout.Forward

/-- A name with multiple assignments has source-order semantics.
Only a single definition can supply a value before its first use. -/
def shadowed (cs : List Script.Command) : List String := Id.run do
  let mut seen := []
  let mut repeated := []
  for (name,_) in cs.flatMap definitions do
    if name == "." || name.startsWith ScriptWords.tag then continue
    if seen.contains name then repeated := name :: repeated
    else seen := name :: seen
  return repeated

def facts (skip : List String) (p : Plan ps) : Script.Later :=
  ⟨p.symbols.filter (fun (s,_) => !s.startsWith "\x01" && !skip.contains s),p.sections⟩

/-- A top-level constant may determine a section address even before
a first traversal is possible. Do not guess the location counter or
the visibility of definitions at the later source position. -/
def independent : Script.Tree → Bool
  | .atom s => s != "."
  | .unary _ a => independent a
  | .infixOp _ a b | .pair _ a b => independent a && independent b
  | .call fn a => fn != "DEFINED" && fn != "ALIGN" && fn != "BLOCK" && independent a
  | .branch t a b => independent t && independent a && independent b

def constants (e : Script.Env) (cs : List Script.Command) (skip : List String)
    (known : Bindings) : Nat → Bindings
  | 0 => known
  | n+1 =>
    let env := {e with later := some {symbols := known}}
    let more := cs.filterMap fun c => do
      let t ← c.assignment
      guard (!c.name.isEmpty && c.name != "." && !skip.contains c.name && independent t)
      return (c.name,← Script.resolve env t)
    if more.length ≤ known.length then known else constants e cs skip more n

abbrev Pass (ps : List Part) := Script.Env → Option (Plan ps)

def discover (survey : Pass ps) (e : Script.Env) (skip : List String)
    (prior : Script.Later) : Nat → Option Script.Later
  | 0 => none
  | n+1 => do
    let p ← survey {e with later := some prior}
    let next := facts skip p
    if decide (next = prior) then return next
    discover survey e skip next n

/-- Most scripts need exactly one walk. Even on the fallback path the
result comes from a strict walk. Earlier measurements are never emitted. -/
def resolve (strict survey : Pass ps) (e : Script.Env) (cs : List Script.Command) : Option (Plan ps) := do
  if let some p := strict e then return p
  let skip := shadowed cs
  let seed := constants e cs skip [] cs.length
  let fuel := (cs.flatMap definitions).length + 3
  let later ← discover survey e skip {symbols := seed} fuel
  let p ← strict {e with later := some later}
  guard (decide (facts skip p = later))
  return p

end ScriptLayout.Forward
end LinkReference.Packing
