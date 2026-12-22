import DynScriptOrder

/-! GNU fill expressions retain a hexadecimal literal's written byte
width. Arithmetic values use the low four bytes, most significant first.
Each location-counter advance or input alignment starts a new pattern. -/
namespace Relr.Dynamic.Script.Fill

private def pairs : List Char → Option (List Nat)
  | [] => some []
  | a::b::tail => do return (← digits 16 [a,b])::(← pairs tail)
  | [_] => none

def hexadecimal : Tree → Option (List Nat)
  | .call "" t | .call "ABSOLUTE" t | .unary "+" t => hexadecimal t
  | .atom s => do
    let '0'::x::ds := s.toList | none
    guard (x.toLower == 'x' && !ds.isEmpty)
    pairs (if ds.length%2 == 0 then ds else '0'::ds)
  | _ => none

/-- A fill is a parse-time constant. Region and page constants are
available, but input symbols and the final layout are not. -/
private def available : Tree → Bool
  | .atom s => s != "SIZEOF_HEADERS"
  | .call "ALIGN" _ => false
  | .unary _ t | .call _ t => available t
  | .pair _ a b | .infixOp _ a b => available a && available b
  | .branch c a b => available c && available a && available b

def pattern (e : Env) (t : Tree) : Option (Array Nat) := do
  if let some bs := hexadecimal t then return bs.toArray
  guard (available t)
  let env : Env := {lld := e.lld,regions := e.regions,page := e.page,common := e.common}
  let value := (publish env (← eval env t)).1
  guard (!e.lld || value < 2^32)
  return (octets 4 value).reverse.toArray

def byte (pattern : Array Nat) (i : Nat) := pattern[i % pattern.size]?.getD 0

def bytes (pattern : Array Nat) (n : Nat) :=
  if pattern.isEmpty then List.replicate n 0 else (List.range n).map (byte pattern)

/-- A complete operand ends the trailer unless an operator, conditional
or parenthesized argument continues it. Leave the next output or
assignment untouched, including a following /DISCARD/. -/
private def length (s : Scan) : Words → Nat
  | [] => 0
  | t::ts =>
    if s.depth == 0 && s.ternary == 0 && s.operand &&
        ((operator t).isNone && t != "?" && t != "(" || (t == "/" && ts.head? == some "DISCARD"))
    then 0 else 1 + length (scan s (0,t)) ts

def trailer : Words → Option (List Action × Words)
  | "="::ts => do
    let n := length {} ts
    return ([.fill (← expression (ts.take n))],ts.drop n)
  | ts => some ([],ts)

structure Span where
  addr : Nat
  size : Nat
  pattern : Array Nat

/-- No interval is materialized for NOBITS, even for an explicit fill.
An empty pattern means that no fill was requested. -/
def record (zero : Bool) (style : Array Nat) (lo hi : Nat) (rest : List Span) :=
  if zero || style.isEmpty || hi ≤ lo then rest else ⟨lo,hi-lo,style⟩::rest

end Relr.Dynamic.Script.Fill
