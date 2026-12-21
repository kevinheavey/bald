import Unresolved

/-! Compute the last explicit operand and the last warning switch
independently. Both permissions accumulate even when hidden by a
later spelling. -/
open Aeneas Aeneas.Std Result unresolved
namespace Wasm.Undefined

def initial : Requests := ⟨none,false,false,false⟩

def change (q : Requests) : Flag → Requests
  | .Symbols s => { q with symbols := some s }
  | .Warn => { q with warn := true }
  | .Error => { q with warn := false }
  | .AllowUndefined => { q with allow := true }
  | .ImportUndefined => { q with «import» := true }

def operand : Flag → Option Str
  | .Symbols s => some s
  | _ => none

def severity : Flag → Option Bool
  | .Warn => some true
  | .Error => some false
  | _ => none

def state (xs : List Flag) (q : Requests) : Requests :=
  ⟨(xs.reverse.findSome? operand).or q.symbols,
   (xs.reverse.findSome? severity).getD q.warn,
   q.allow || xs.any (fun f => match f with | .AllowUndefined => true | _ => false),
   q.import || xs.any (fun f => match f with | .ImportUndefined => true | _ => false)⟩

def run : List Flag → Requests → Result Requests
  | [], q => ok q
  | f::fs, q => event q f >>= run fs

theorem start : fresh = ok initial := by
  simp [fresh,Requests.Insts.CoreDefaultDefault.default,initial,
    core.default.DefaultBool.default,core.option.Option.Insts.CoreDefaultDefault.default]

theorem event_eq (q : Requests) (f : Flag) : event q f = ok (change q f) := by
  cases f <;> rfl

theorem history (xs : List Flag) (q : Requests) : run xs q = ok (state xs q) := by
  induction xs generalizing q with
  | nil => simp [run,state]
  | cons f xs ih =>
    rw [run,event_eq,bind_tc_ok,ih]
    cases f <;> simp [state,List.findSome?_append,change,operand,severity]

#print axioms start
#print axioms event_eq
#print axioms history
end Wasm.Undefined
