import DynScriptPlan
import LinkObjects

/-! Several script files may contribute to the same SECTIONS list.
Keep assignments in source order and keep memory and program header
declarations outside that list. -/
namespace LinkReference.ScriptSource
open Relr.Dynamic LinkObjects

def brace (acc : Nat × Option Nat) (t : Nat × String) : Nat × Option Nat :=
  if acc.2.isSome then acc
  else if t.2 == "}" then (acc.1 - 1,if acc.1 == 0 then some t.1 else none)
  else if t.2 == "{" then (acc.1+1,none) else acc

def block (ts : Script.Words) : Option Script.Slice := do
  let i ← (ts.indexed.foldl brace (0,none)).2
  let p ← Script.cut ts i
  guard (p.op == "}")
  return p

theorem block_exact {ts p} (ok : block ts = some p) :
    p.left ++ "}" :: p.right = ts := by
  obtain ⟨_,_,ok⟩ := Script.bind_ok.mp ok
  obtain ⟨s,hit,ok⟩ := Script.bind_ok.mp ok
  obtain ⟨_,test,eq⟩ := Script.bind_ok.mp ok
  cases eq
  have close := beq_iff_eq.mp (Script.guard_ok test)
  simpa [close] using Script.cut_join hit

structure Parts where
  headers : Array String := #[]
  body : Array String := #[]
  sections : Bool := false

def collect : Nat → Script.Words → Parts → Option Parts
  | _,[],s => some s
  | 0,_,_ => none
  | k+1,";"::ts,s => collect k ts s
  | k+1,t::"{"::ts,s => do
    let p ← block ts
    if t == "SECTIONS" then
      collect k p.right {s with body := s.body ++ p.left.toArray,sections := true}
    else
      guard (t == "MEMORY" || t == "PHDRS")
      let hs := s.headers ++ #[t,"{"] ++ p.left.toArray ++ #["}"]
      collect k p.right {s with headers := hs}
  | k+1,"ASSERT"::"("::ts,s => do
    let p ← Script.argument ts
    let body := s.body ++ #["ASSERT","("] ++ p.left.toArray ++ #[")"]
    collect k p.right {s with body}
  | k+1,ts,s => do
    let p ← Script.splitOn ts ";"
    let body := s.body ++ p.left.toArray ++ #[";"]
    collect k p.right {s with body}

def combine (src : Option String) : ResultOf (Option String) := do
  let some text := src | return none
  let some ts := Script.layoutTokens text | throw "unsupported script"
  if ts.all (· == ";") then return none
  let some s := collect (ts.length+1) ts {} | throw "unsupported script structure"
  unless s.sections do throw "unsupported script without SECTIONS"
  let words := s.headers.toList ++ ["SECTIONS","{"] ++ s.body.toList ++ ["}"]
  return some (String.intercalate " " words)

end LinkReference.ScriptSource
