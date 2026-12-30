import CoffOptions
import CoffObjectExample
import CoffCases
import Evaluate

/-! `options_exact` for an object with two `.drectve` sections and a symbol that declares a third. -/
open Aeneas Aeneas.Std Result bald_coff CoffCases
open LinkBytes (bytes)
namespace CoffOptionExample
set_option maxRecDepth 100000

def data : Slice Std.U8 := .from optionBytes (by rw [show optionBytes.length = 150 by decide +kernel]; scalar_tac)

run_def headers : ParsedHeaders.read "a" data
run_def symbols : ParsedHeaders.decode_symbols headers
run_def table : good symbols.1
run_def object : ParsedHeaders.finish symbols.2 table

/-- What the Lean linker reads in the same bytes. -/
private theorem read : ∃ o, PeLink.readObject "a" (bytes data.val) = .ok o ∧ o.directives = [" /export:f "," /include:\"g\" -x "] := by
  rw [show data.val = optionBytes from Slice.from_val ..]
  have : (match PeLink.readObject "a" (bytes optionBytes) with | .ok o => o.directives == [" /export:f "," /include:\"g\" -x "] | .error _ => false) = true := by decide +kernel
  cases h : PeLink.readObject "a" (bytes optionBytes) with
  | ok o => rw [h] at this; exact ⟨o,rfl,by simpa using this⟩
  | error e => rw [h] at this; cases this

/-- **Bald has the options of both texts, one and two, and those of the second count.** -/
theorem second : ∃ xs ys, xs.length = 1 ∧ ys.length = 2 ∧ (∃ raw : Slice Std.U8, raw.val = firstText ∧ CoffOptions.Items raw xs) ∧ (∃ raw : Slice Std.U8, raw.val = secondText ∧ CoffOptions.Items raw ys) ∧
    object.notes.directives.val.map (·.directive) = xs ++ ys ∧ object.notes.directive_start.val = xs.length := by
  obtain ⟨o,lean,texts⟩ := read
  obtain ⟨lists,each,all,last⟩ := CoffOptions.options_exact (by rw [show data.val = optionBytes from Slice.from_val ..]; decide +kernel) headers_run symbols_run object_run lean
  rw [texts] at each
  match lists, each with
  | [xs,ys], .cons ⟨a,ta,ia⟩ (.cons ⟨b,tb,ib⟩ .nil) =>
    have start : object.notes.directive_start.val = 1 := by decide +kernel
    have three : (object.notes.directives.val.map (·.directive)).length = 3 := by rw [List.length_map]; decide +kernel
    have first : xs.length = 1 := by simpa [start] using last.symm
    have : ys.length = 2 := by rw [all] at three; simp [first] at three; omega
    exact ⟨xs,ys,first,this,⟨a,(CoffOptions.text_inj ((show CoffNames.text firstText = " /export:f " by decide +kernel).trans ta)).symm,ia⟩,
      ⟨b,(CoffOptions.text_inj ((show CoffNames.text secondText = " /include:\"g\" -x " by decide +kernel).trans tb)).symm,ib⟩,by simpa using all,by rw [start,first]⟩

#print axioms second
end CoffOptionExample
