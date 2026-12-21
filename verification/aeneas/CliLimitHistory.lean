import CliLimitGate

/-! A sequence of calls on switch words. Other handlers can change the
diagnostic state between calls, so this theorem concerns the COFF limit
handler alone. Its initial live limit and pending error are arbitrary. -/
open Aeneas Aeneas.Std Result CliText CliNumeric
namespace CliLimit

def run (d : CliWidths.Driver) : State → List Str → Result State
  | s, [] => ok s
  | s, w :: ws => do
    let next ← handle d w s.selected
    run d (next.getD s) ws

def owned (d : CliWidths.Driver) : Bool → List Str → List Str
  | _, [] => []
  | old, w :: ws =>
    if supported d ∧ matchesKey (bytes w) ∧ (slash (bytes w) || decide (d = .Coff) || old) then
      w :: owned d (old || slash (bytes w)) ws
    else owned d old ws

def winning (s : State) (words : List Str) : State :=
  let chosen := (words.getLast?.map (fun w => replace w s.selected)).getD s
  { chosen with selected := s.selected || words.any (fun w => slash (bytes w)) }

private theorem cons (s : State) (w : Str) (ws : List Str) :
    winning s (w :: ws) = winning (replace w s.selected) ws := by
  cases ws with
  | nil => simp [winning,replace]
  | cons v vs =>
    have tail : (w :: v :: vs).getLast? = (v :: vs).getLast? := by simp
    have some : ∃ x, (v :: vs).getLast? = Option.some x :=
      ⟨(v :: vs).getLast (by simp),List.getLast?_eq_some_getLast (by simp)⟩
    obtain ⟨x,last⟩ := some
    simp only [winning,tail,last,Option.map_some,Option.getD_some,List.any_cons,replace,Bool.or_assoc]

theorem history (d : CliWidths.Driver) (s : State) (ws : List Str)
    (valid : ∀ w ∈ ws, AsciiEdges w) :
    run d s ws = ok (winning s (owned d s.selected ws)) := by
  induction ws generalizing s with
  | nil => simp [run,owned,winning]
  | cons w ws ih =>
    have rest : ∀ x ∈ ws, AsciiEdges x := fun x hx => valid x (by simp [hx])
    rw [run, gate _ _ _ (valid w (by simp)), bind_ok, owned]
    by_cases use : supported d
    · by_cases okWord : matchesKey (bytes w) ∧ (slash (bytes w) || decide (d = .Coff) || s.selected)
      · simp only [selected, plan, use, okWord, ↓reduceIte,true_and,Option.getD_some,cons]
        exact ih _ rest
      · simp only [selected, plan, use, okWord, ↓reduceIte,true_and,Option.getD_none]
        exact ih _ rest
    · simp [selected, use]
      exact ih _ rest

theorem last (d : CliWidths.Driver) (s : State) (ws : List Str)
    (valid : ∀ w ∈ ws, AsciiEdges w) (w : Str) (lastWord : (owned d s.selected ws).getLast? = some w) :
    ∃ out, run d s ws = ok out ∧ out.current = (amount w).getD 20 ∧
      out.pending = (if (amount w).isSome then none else some (operand w)) ∧
      (s.selected → out.selected) := by
  rw [history d s ws valid]
  refine ⟨_,rfl,?_⟩
  simp [winning,lastWord,replace]
  exact fun h => Or.inl h

end CliLimit
