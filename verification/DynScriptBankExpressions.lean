import DynScriptEval

/-! Read MEMORY bounds before placing any sections. Only complete earlier
declarations may supply ORIGIN or LENGTH. Neither dot nor section and
symbol addresses are available during this pass. -/
namespace Relr.Dynamic.Script

def initial (lld : Bool) (banks : List Region.Memory) : Env :=
  {lld,banks,regions := banks.map fun m => (m.name,m.bank.origin,m.bank.length)}

namespace BankExpr
open Region (Memory)

/-- Check the whole expression, even the unchosen arm of a conditional. -/
def closed (ms : List Memory) : Tree → Bool
  | .atom s => (literal false s).isSome
  | .unary _ a => closed ms a
  | .infixOp _ a b => closed ms a && closed ms b
  | .branch c a b => closed ms c && closed ms a && closed ms b
  | .pair fn a b => ["MIN","MAX","ALIGN"].contains fn && closed ms a && closed ms b
  | .call fn a =>
    if fn == "ORIGIN" || fn == "LENGTH" then
      match a with
      | .atom name => ms.any (·.name == unquote name)
      | _ => false
    else ["","ABSOLUTE","LOG2CEIL"].contains fn && closed ms a

def value (ms : List Memory) (ts : Words) : Option Nat := do
  let t ← expression ts
  guard (closed ms t)
  let e := initial false ms
  let n := (publish e (← eval e t)).1
  guard (n < Place.bound)
  return n

def header (ts : Words) : Option (String × Words) := do
  let (attrs,":"::org::"="::rest) ← Region.attributes ts | none
  guard (["origin","org","o"].contains org.toLower)
  return (attrs,rest)

/-- A newline is optional. The next bank starts with a name, optional
attributes and a colon followed by an origin key. A nested comma belongs
to the expression. -/
def split (depth : Nat) : Words → Words × Words
  | [] => ([],[])
  | t::ts =>
    if depth == 0 && ([",",";","}"].contains t ||
        (t.toList.all ident && (header ts).isSome)) then ([],t::ts)
    else
      let d := if t == "(" then depth+1 else if t == ")" then depth-1 else depth
      let p := split d ts
      (t::p.1,p.2)

def declaration (ms : List Memory) (name : String) (ts : Words) : Option (Memory × Words) := do
  guard (!name.isEmpty && name.toList.all ident && !(ms.any (·.name == name)))
  let (attrs,ts) ← header ts
  let (a,","::len::"="::ts) := split 0 ts | none
  guard (["length","len","l"].contains len.toLower)
  let (b,rest) := split 0 ts
  let start ← value ms a
  let size ← value ms b
  return (⟨name,attrs,⟨start,size⟩,start⟩,rest)

def declarations : Nat → List Memory → Words → Option (List Memory × Words)
  | _,ms,"}"::ts => some (ms.reverse,ts)
  | k+1,ms,";"::ts => declarations k ms ts
  | k+1,ms,name::ts => do
    let (m,rest) ← declaration ms name ts
    declarations k (m::ms) rest
  | _,_,_ => none

end BankExpr
end Relr.Dynamic.Script
