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

def reserved (p : Part) := (Script.spelling p.scriptInput).startsWith ScriptWords.storage

/-- The reservation is emitted at the end of its body. Back up by its
measured width so it replaces, rather than extends, the reserved range.
During sizing a zero-width marker leaves the whole range as padding. -/
def cursor (p : Part) (dot : Nat) := if reserved p then dot - p.size else dot

def fitsReservation (p : Part) (prev dot : Nat) :=
  !reserved p || p.size == 0 || prev + p.size == dot

def schedule (ctx : Globals) (zero : Bool) (e : Script.Env) (prev : Nat) :
    List Event → Option Schedule
  | [] => do
    guard (fitsGap zero prev e.dot)
    return ⟨[e.dot-prev],e.symbols⟩
  | .emit p :: es => do
    let atDot := cursor p e.dot
    let addr := start p atDot
    guard (fitsReservation p prev e.dot && prev ≤ atDot)
    guard (fitsGap zero prev addr && addr+p.size < 2^47)
    let next := addr+p.size
    let tail ← schedule ctx zero (ctx.insert e p addr) next es
    return {tail with padding := (atDot-prev)::tail.padding}
  | .assign name t :: es => do
    schedule ctx zero (← ScriptWords.assign e name t) prev es
  | .check t :: es => do
    let v ← Script.eval e t
    guard (v.n != 0)
    schedule ctx zero e prev es

end LinkReference.Packing.ScriptLayout
