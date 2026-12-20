import CliNamesRefines

/-! A false positive in the raw scan costs a traversal. A false negative
could silently switch grammars. Prove that skipping a traversal preserves
the complete target, including the PE variant. -/
open Aeneas Aeneas.Std Result bald_driver_options
open CliGroups CliDriver CliDriver.Extracted CliNumeric
namespace CliChoice.Extracted
attribute [local implicit_reducible] Str
set_option maxHeartbeats 1400000

private theorem pe_no_prefix (v : Str) (hit : (classify v).isPe) : startsM v = false := by
  by_cases x : v = toStr "i386pe"
  · subst v; decide +kernel
  by_cases y : v = toStr "i386pep"
  · subst v; decide +kernel
  by_cases a : v = toStr "arm64pe"
  · subst v; decide +kernel
  by_cases ec : v = toStr "arm64ecpe"
  · subst v; decide +kernel
  by_cases t : v = toStr "thumb2pe"
  · subst v; decide +kernel
  simp [classify, Target.isPe, x, y, a, ec, t] at hit

private theorem direct (o : Origin) (v : Str) (hit : (classify (stripGld o v)).isPe) :
    possible o false v := by
  have same : stripM v = v := by
    unfold stripM
    split
    · rename_i m
      have other : (Slice.val v).take 3 ≠ [103#u8, 108#u8, 100#u8] := by
        intro gld
        have twice := congrArg (List.take 2) gld
        simp [List.take_take, m] at twice
      have identity : stripGld o v = v := by simp [stripGld, other]
      rw [identity] at hit
      have notM := pe_no_prefix v hit
      simp [startsM, m] at notM
    · rfl
  simpa [possible, same] using hit

def win (o : Origin) (fallback : Target) (word : String → Str) (ws : List String)
    (width : Grammar → Arity) : Option Str :=
  let group := ballot names (fun v => (classify (stripGld o v)).isPe) fallback.isPe word
  result o none (history (ofArgs ws width group) o fallback.isPe 0)

theorem input (o : Origin) (fallback : Target) (word : String → Str) (ws : List String)
    (width : Grammar → Arity) (v : Str) (chosen : v ∈ win o fallback word ws width) :
    (toStr "-m" ∈ ws.map word ∧ v ∈ ws.map word) ∨
      ∃ x ∈ ws, startsM (word x) ∧ v = stripM (word x) := by
  rcases source names (fun v => (classify (stripGld o v)).isPe) fallback.isPe word o ws width v chosen
      with both | ⟨x, mem, joined⟩
  · exact .inl both
  · exact .inr ⟨x, mem, attached joined⟩

theorem eligible (o : Origin) (fallback : Target) (word : String → Str) (ws : List String)
    (width : Grammar → Arity) (v : Str) (chosen : v ∈ win o fallback word ws width)
    (relevant : fallback.isPe ∨ (classify (stripGld o v)).isPe) :
    (ws.map word).any (possible o fallback.isPe) := by
  apply List.any_eq_true.mpr
  rcases input o fallback word ws width v chosen with ⟨m, value⟩ | ⟨x, mem, h, rfl⟩
  · cases pe : fallback.isPe
    · exact ⟨v, value, direct o v (relevant.resolve_left (by simp [pe]))⟩
    · exact ⟨toStr "-m", m, by simp [possible]; decide +kernel⟩
  · refine ⟨word x, List.mem_map_of_mem mem, ?_⟩
    cases pe : fallback.isPe
    · exact relevant.resolve_left (by simp [pe])
    · exact h

def outcome (o : Origin) (fallback : Target) (winner : Option Str) : Target :=
  ((winner.map (stripGld o)).map classify).getD fallback

/-- The raw string API may skip a non-PE name when the default is
already non-PE. The effective target is always the same. -/
theorem safe (o : Origin) (fallback : Target) (word : String → Str) (ws : List String)
    (width : Grammar → Arity) (skip : (ws.map word).any (possible o fallback.isPe) = false) :
    outcome o fallback (win o fallback word ws width) = fallback := by
  cases h : win o fallback word ws width with
  | none => rfl
  | some v =>
    have neither : ¬(fallback.isPe ∨ (classify (stripGld o v)).isPe) :=
      fun h' => Bool.false_ne_true (skip.symm.trans (eligible o fallback word ws width v h h'))
    simp [Target.isPe] at neither
    exact neither.2.trans neither.1.symm

end CliChoice.Extracted
