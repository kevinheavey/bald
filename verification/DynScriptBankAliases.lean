import DynScriptOrder
import DynScriptBankExpressions

/-! REGION_ALIAS introduces another name for an existing bank. Resolve
chains at declaration time so a name can never acquire a second cursor.
Rewrite only the bank operands of commands and expressions. -/
namespace Relr.Dynamic.Script

structure Banks where
  entries : List Region.Memory
  aliases : List (String × String) := []

namespace Banks

def target (s : Banks) (name : String) : String :=
  (s.aliases.lookup name).getD name

def bank (s : Banks) (name : String) := s.target (unquote name)

def real (s : Banks) (name : String) := s.entries.any (·.name == name)

def add (s : Banks) (name source : String) : Option Banks := do
  let to := s.target source
  guard (!name.isEmpty && name.toList.all ident && !s.real name &&
    (s.aliases.lookup name).isNone && s.real to)
  return {s with aliases := (name,to)::s.aliases}

def read : Nat → Banks → Words → Option (Banks × Words)
  | k+1,s,"REGION_ALIAS"::"("::a::","::b::")"::ts => do
    let next ← s.add (unquote a) (unquote b)
    read k next ts
  | k+1,s,";"::ts => read k s ts
  | _,s,ts => some (s,ts)

def expression (s : Banks) : Tree → Tree
  | .atom t => .atom t
  | .unary op a => .unary op (s.expression a)
  | .infixOp op a b => .infixOp op (s.expression a) (s.expression b)
  | .branch c a b => .branch (s.expression c) (s.expression a) (s.expression b)
  | .pair fn a b => .pair fn (s.expression a) (s.expression b)
  | .call fn a =>
    if fn == "ORIGIN" || fn == "LENGTH" then
      match a with
      | .atom k => .call fn (.atom (s.bank k))
      | _ => .call fn a
    else .call fn (s.expression a)

def action (s : Banks) : Action → Action
  | .select sel => .select sel
  | .assign n t => .assign n (s.expression t)
  | .bytes n t => .bytes n (s.expression t)
  | .fill t => .fill (s.expression t)
  | .check t => .check (s.expression t)

def apply (s : Banks) (c : Command) : Command :=
  let x := {c with banks := s.entries,bank := c.bank.map s.bank,loadBank := c.loadBank.map s.bank}
  if s.aliases.isEmpty then x
  else {x with
    address := c.address.map s.expression,minimum := c.minimum.map s.expression
    subalign := c.subalign.map s.expression
    load := c.load.map s.expression,assignment := c.assignment.map s.expression,body := c.body.map s.action}

theorem formed (s : Banks) (c : Command) (h : c.assignment = none ∨ c.body = []) :
    (s.apply c).assignment = none ∨ (s.apply c).body = [] := by
  rcases h with h|h <;> unfold apply <;> split <;> simp [h]

end Banks
end Relr.Dynamic.Script
