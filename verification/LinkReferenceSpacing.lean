import LinkReferenceScriptGlobals

/-! A section body is a sequence of contributions, assignments to the
location counter and assertions. Compute only the distances to reserve,
so even very sparse NOBITS outputs need no temporary byte buffer. -/
namespace LinkReference.Packing.ScriptLayout
open LinkObjects Relr.Dynamic

inductive Event where
  | emit (p : Part)
  | assign (name : String) (t : Script.Tree)
  | check (t : Script.Tree)

def Event.part : Event → Option Part
  | .emit p => some p
  | _ => none

def inputs (es : List Event) := es.filterMap Event.part

/-- Match the standalone interpreter's limit for generated padding in
file-backed output. Include any alignment after the explicit movement. -/
def fitsGap (zero : Bool) (prev next : Nat) := zero || decide (next - prev ≤ 2^20)

abbrev Bindings := List (String × Nat × Option String)

structure Schedule where
  padding : List Nat
  symbols : Bindings

def schedule (ctx : Globals) (zero : Bool) (e : Script.Env) (prev : Nat) :
    List Event → Option Schedule
  | [] => do
    guard (fitsGap zero prev e.dot)
    return ⟨[e.dot-prev],e.symbols⟩
  | .emit p :: es => do
    let addr := start p e.dot
    guard (fitsGap zero prev addr && addr+p.size < 2^47)
    let next := addr+p.size
    let tail ← schedule ctx zero (ctx.insert e p addr) next es
    return {tail with padding := (e.dot-prev)::tail.padding}
  | .assign name t :: es => do
    schedule ctx zero (← ScriptWords.assign e name t) prev es
  | .check t :: es => do
    let v ← Script.eval e t
    guard (v.n != 0)
    schedule ctx zero e prev es

end LinkReference.Packing.ScriptLayout
