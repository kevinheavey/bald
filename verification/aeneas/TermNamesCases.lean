import ArgsDiagnostics

/-! Observations on four terminal names. -/
open Aeneas Aeneas.Std Result bald_args_diagnostics
namespace TermNamesCases

def colored (term : String) (h : term.toList.length ≤ 16 := by decide) : Option Bool :=
  match (terminal.ansi_name (.from (term.toList.map fun c => ⟨BitVec.ofNat 8 c.toNat⟩)
    (by have := Std.Usize.max_def; simp; scalar_tac))).match with
  | .ok v => some v
  | _ => none

def TermWhole := colored "kitty"
def TermLast := colored "linux"
def TermPrefix := colored "vt100-w"
def TermSuffix := colored "dumb-256color"

end TermNamesCases
