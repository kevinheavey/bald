import CliOperandRefines
import CliVisibleModes

/-! Link-mode dispatch and separate operand consumption share a single
production entry point. A switch never reads the word following it,
including when the selection fails. Nonmembers reach operand dispatch
with the original output mode. -/
open Aeneas Aeneas.Std Result core.iter.traits.iterator
open bald_args_parse_a.link_mode bald_args_parse_a.bald_args_output_mode
open bald_args_parse_a.bald_args_spelling.link_mode
open CliMode CliMode.Extracted CliOperand CliVisibleModes

namespace CliRoute

def spelling (w : Str) := CliSwitch.Extracted.lookup w CliSwitch.Extracted.catalogue

def selection (lld : Bool) (h : List Kind) (tag : LinkMode) :
    core.result.Result Unit Str × OutputMode :=
  match request tag with
  | none => (.Ok (), encode (describe lld h))
  | some k => selected (describe lld h) (match check lld h k with
    | some e => .error e
    | none => .ok (describe lld (k :: h)))

variable {I : Type} (it : Iterator I Str)

theorem switch (lld llvm : Bool) (h : List Kind) (w : Str) (i : I)
    (tag : LinkMode) (known : spelling w = some tag) :
    let chosen := selection lld h tag
    route it (encode (describe lld h)) w i llvm false false =
      ok (some (.Switch tag chosen.1), chosen.2, i) := by
  unfold spelling at known
  simp only [route, bind_ok, CliVisibleModes.dispatch, known, selection, Bool.false_eq_true,
    ↓reduceIte]
  cases request tag with
  | none => simp
  | some k =>
    simp [select_history]
    cases check lld h k <;> simp [selected]

theorem semantics (lld : Bool) (h : List Kind) :
    OutputMode.lld (encode (describe lld h)) = ok lld := by
  cases lld
  · cases h with
    | nil => rfl
    | cons k ks => cases k <;> rfl
  · rfl

theorem fallback (lld llvm : Bool) (h : List Kind) (w : Str) (i : I)
    (other : spelling w = none) :
    route it (encode (describe lld h)) w i llvm false false = (do
      let (action, j) ← consume it lld i (need w llvm false)
      ok (action.map Route.Value, encode (describe lld h), j)) := by
  unfold spelling at other
  simp [route, CliVisibleModes.dispatch, other, semantics, CliOperand.decision]
  congr 1
  funext pair
  rcases pair with ⟨_ | value, j⟩ <;> simp

end CliRoute
