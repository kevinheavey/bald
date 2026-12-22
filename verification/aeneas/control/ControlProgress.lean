import ControlProjection

/-! A finite normal execution exists whenever all the answers used
at switches name actual arms. Check that all edges lead forward to
other blocks of the same program. Holes cannot be jump targets. -/
open Aeneas.Control Aeneas.Control.Data
namespace Observe.Contract
variable {α : Type} {i j : Nat} {ask : Answers}

def every (f : Nat → Bool) : Exit → Bool
  | .jump k => f k
  | .switch _ cases other => cases.all (fun x => f x.2) && other.all f
  | .ret => true
  | .abort => false

theorem selected {exit : Exit} {f : Nat → Bool}
    (go : successor ask exit = some j) (ok : every f exit) : f j := by
  cases exit with
  | jump => cases go; exact ok
  | switch t cases other =>
    simp only [every,Bool.and_eq_true] at ok
    simp only [successor] at go
    cases h : cases.lookup (ask t) with
    | none => simp [h] at go; simpa [go] using ok.2
    | some x =>
      simp [h] at go
      subst x
      exact List.all_eq_true.mp ok.1 _ (hit h)
  | _ => contradiction

def progress (ps : Chunks) (t : Table) (accept : Exit → Bool) (pc : Nat) : Bool :=
  match read ps pc with
  | some (some b) => (t.row? pc).isSome && accept b.exit &&
      every (fun k => pc < k && (read ps k).join.isSome) b.exit
  | _ => true

theorem terminates {ps : Chunks} {t : Table} {accept : Exit → Bool} (emit : Events α)
    (checked : ∀ pc, pc < (flatten ps).size → progress ps t accept pc = true)
    (admitted : ∀ exit, accept exit = true → exit = .ret ∨ ∃ j, successor ask exit = some j)
    (start : (read ps i).join.isSome) :
    ∃ xs, Trace (fromProgram (flatten ps) t emit) ask i xs := by
  suffices ∀ n pc, (read ps pc).join.isSome → (flatten ps).size < pc+n →
      ∃ xs, Trace (fromProgram (flatten ps) t emit) ask pc xs from
    this ((flatten ps).size+1) i start (by omega)
  intro n
  induction n with
  | zero =>
    intro pc block endAt
    rw [at_block,Array.getElem?_eq_none (by omega)] at block
    contradiction
  | succ n ih =>
    intro pc block endAt
    obtain ⟨b,atPC⟩ := Option.isSome_iff_exists.mp block
    have pos : (flatten ps)[pc]? = some (some b) := by
      rw [at_block] at atPC
      cases h : (flatten ps)[pc]? <;> rw [h] at atPC
      · contradiction
      · exact congrArg some atPC
    have ok := checked pc (Array.getElem?_eq_some_iff.mp pos).choose
    simp only [progress,at_block,pos,Bool.and_eq_true] at ok
    obtain ⟨⟨existsRow,accepted⟩,forward⟩ := ok
    obtain ⟨row,data⟩ := Option.isSome_iff_exists.mp existsRow
    have here : fromProgram (flatten ps) t emit pc = some (emit pc row,b.exit) := by
      simp [fromProgram,pos,data]
    rcases admitted _ accepted with stop | ⟨j,next⟩
    · rw [stop] at here
      exact ⟨_,.done here⟩
    · have advance := selected next forward
      simp only [Bool.and_eq_true,decide_eq_true_eq] at advance
      obtain ⟨ys,run⟩ := ih j (by rw [at_block]; exact advance.2) (by omega)
      exact ⟨_,.step here next run⟩

end Observe.Contract
