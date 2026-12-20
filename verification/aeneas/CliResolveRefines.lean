import CliOfferRefines
import CliFilterRefines

/-! Assemble the extracted decisions on a single invocation. The
three-line Rust adapter constructs two closures that capture argv. Here
we explicitly supply those captures and the Rust functions they call. -/
open Aeneas Aeneas.Std Result bald_driver_options
open CliGroups CliDriver CliDriver.Extracted CliNumeric
namespace CliChoice.Extracted

variable {σ τ : Type} [scan.Arity σ] [scan.Spellings τ]

private def reader (o : ProgramDriver) (args : Slice Str) (fallback : Bool)
    (atHead : Driver × Std.Usize) : Result (Std.Usize × Option (scan.Selection Str)) :=
  scan.Options.selection ⟨args, atHead.2, atHead.1⟩ o fallback

private def search (args : Slice Str) (q : Driver × Std.Usize × Std.Usize) : Result (Bool × Std.Usize) :=
  scan.Options.seek args q.1 q.2.1 q.2.2

@[instance_reducible] def engine : scan.Emulation (σ × τ) where
  resolve o args fallback := scan.choose (BuiltinFn _ _) (BuiltinFn _ _) o (Slice.len args) fallback
    (reader o args fallback) (search args)

variable (o : Origin) (fallback : Target) (ws : List String) (word : String → Str)
    (args : Slice Str) (full : args.val = ws.map word) (sep : ∀ x, word x = toStr "--" ↔ x = "--")
    (width : Grammar → Arity)
    (tables : ∀ (g : Grammar) (x : String) (y : Option String), ∃ n : Std.Usize,
      scan.operand_count (driver g) (word x) (y.map word) = ok n ∧ n.val = width g x y)
    (edges : ∀ x, AsciiEdges (word x))

include full sep tables edges in
theorem traversal :
    let _ : scan.Emulation (σ × τ) := engine
    scan.visible_override (origin o) args fallback.isPe = ok (win o fallback word ws width) := by
  exact select (BuiltinFn _ _) (reader (origin o) args fallback.isPe) (BuiltinFn _ _) (search args)
    o fallback.isPe ws word args full sep width tables edges (fun _ _ => rfl) (fun _ _ _ => rfl)

include full sep tables edges in
/-- The parser and the early PE scan both implement the unfiltered
history specification, including when no full traversal is needed. -/
theorem resolve :
    let _ : scan.Emulation (σ × τ) := engine
    let _ : bald_args_pe_gnu.Resolve (σ × τ) := common
    let t := outcome o fallback (win o fallback word ws width)
    scan.select_pe (origin o) args fallback.isPe = ok t.isPe ∧
    (personality fallback).overridden (program o) args = ok (personality t) ∧
    (personality t).is_pe = ok t.isPe := by
  let _ : scan.Emulation (σ × τ) := engine
  let _ : bald_args_pe_gnu.Resolve (σ × τ) := common
  let winner := win o fallback word ws width
  let quick := (ws.map word).any (possible o fallback.isPe)
  let visible := if quick then winner else none
  have all : ∀ v ∈ ws.map word, AsciiEdges v := by
    intro v mem
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp mem
    exact edges x
  have h : scan.selected_pe_override (origin o) args fallback.isPe = ok visible := by
    rw [gate o args fallback.isPe (by rw [full]; exact all), full,
      traversal o fallback ws word args full sep width tables edges]
    unfold visible quick winner
    split <;> rfl
  have valid : ∀ v ∈ visible, AsciiEdges v := by
    intro v chosen
    unfold visible at chosen
    split at chosen
    · rcases input o fallback word ws width v chosen with ⟨_, mem⟩ | ⟨x, _, _, rfl⟩
      · exact all _ mem
      · exact strip_edges (edges x)
    · contradiction
  have same : outcome o fallback winner = outcome o fallback visible := by
    unfold visible
    split
    · rfl
    · rename_i no
      exact safe o fallback word ws width (Bool.eq_false_iff.mpr no)
  dsimp only
  rw [show outcome o fallback (win o fallback word ws width) = _ from same]
  exact together o args fallback visible h valid

end CliChoice.Extracted
