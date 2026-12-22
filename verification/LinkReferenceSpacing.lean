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
  | fill (t : Script.Tree)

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
  fills : List Script.Fill.Span := []

def reserved (p : Part) := (Script.spelling p.scriptInput).startsWith ScriptWords.storage

/-- The reservation is emitted at the end of its body. Back up by its
measured width so it replaces, rather than extends, the reserved range.
During sizing a zero-width marker leaves the whole range as padding. -/
def cursor (p : Part) (dot : Nat) := if reserved p then dot - p.size else dot

def fitsReservation (p : Part) (prev dot : Nat) :=
  !reserved p || p.size == 0 || prev + p.size == dot

def schedule (ctx : Globals) (zero : Bool) (e : Script.Env) (prev : Nat)
    (es : List Event) (style : Array Nat := #[]) : Option Schedule :=
  match es with
  | [] => do
    guard (fitsGap zero prev e.dot)
    return {padding := [e.dot-prev],symbols := e.symbols}
  | .emit p :: tail => do
    let atDot := cursor p e.dot
    let addr := start p atDot
    guard (fitsReservation p prev e.dot && prev ≤ atDot)
    guard (fitsGap zero prev addr && addr+p.size < 2^47)
    let next := addr+p.size
    let more ← schedule ctx zero (ctx.insert e p addr) next tail style
    return {more with padding := (atDot-prev)::more.padding
                      fills := Script.Fill.record zero style e.dot addr more.fills}
  | .assign name t :: tail => do
    let next ← ctx.put e name t
    let more ← schedule ctx zero next prev tail style
    return {more with fills := Script.Fill.record zero style e.dot next.dot more.fills}
  | .check t :: tail => do
    ctx.test e t
    schedule ctx zero e prev tail style
  | .fill t :: tail => do
    schedule ctx zero e prev tail (← Script.Fill.pattern e t)

end LinkReference.Packing.ScriptLayout
