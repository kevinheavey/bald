import CliResolveRefines
import CliQuoteRefines

/-! Put the selector, the driver's grammar choice and the quoting pass
on the same argv. Supply the table entries and the Darwin marker. The
composition models the driver-inference path without Wasm overrides. -/
open Aeneas Aeneas.Std Result bald_driver_options
open CliChoice.Extracted CliDriver CliDriver.Extracted CliNumeric
open CliQuote.Extracted bald_response
namespace CliStartup

/-- The fallback makes conversion total for the table's function type.
Every word in the input is required to satisfy the conversion bound. -/
def word (s : String) : Str :=
  if h : s.toByteArray.size ≤ Std.U32.max then toStr s h else toStr ""

theorem represents (s : String) (h : s.toByteArray.size ≤ Std.U32.max) :
    word s = toStr s h := dite_eq_left h

theorem separator (s : String) : word s = toStr "--" ↔ s = "--" := by
  unfold word
  split
  · exact identical
  · rename_i big
    rw [identical]
    have different : s ≠ "--" := by
      rintro rfl
      exact big (by rw [U32.max_eq]; decide +kernel)
    simp [different]

theorem edges (s : String) : AsciiEdges (word s) := by
  unfold word
  split <;> exact ascii_edges _ _

abbrev Table := Driver → Str → Option Str → Std.Usize

def width (table : Table) (d : Driver) : CliGroups.Arity :=
  fun w next => (table d (word w) (next.map word)).val

def coff : Driver → Bool
  | .Coff => true
  | _ => false

def argsOf (ws : List String) (fits : ws.length ≤ Std.Usize.max) : Slice Str :=
  .from (ws.map word) (by simpa using fits)

variable {τ : Type} [scan.Spellings τ]

/-- The selected target determines the grammar used to skip operands.
In particular a GNU PE option can own a quoting word that the initial
GNU grammar would have treated as a separate flag. -/
theorem decide (o : Origin) (fallback : Target) (ws : List String)
    (fits : ws.length ≤ Std.Usize.max) (valid : ∀ s ∈ ws, s.toByteArray.size ≤ Std.U32.max)
    (table : Table) (separate : ∀ d, owns (coff d) (width table d))
    (darwin hostWindows msvc explicit gnu : Bool) (extra : String → Bool) :
    let _ : scan.Arity Unit := ⟨fun d w v => ok (table d w v)⟩
    let _ : scan.Darwin Unit := ⟨fun _ => ok darwin⟩
    let _ : scan.Emulation (Unit × τ) := engine
    let _ : bald_args_pe_gnu.Resolve (Unit × τ) := common
    let args := argsOf ws fits
    let t := outcome o fallback (win o fallback word ws (width table ∘ driver))
    let d := driver (grammar o t.isPe darwin)
    let mode := CliQuote.setting (coff d) (width table d) ws
    (personality fallback).overridden (program o) args = ok (personality t) ∧
      (do
        let pe ← scan.select_pe (origin o) args fallback.isPe
        let selected ← scan.selected_driver (origin o) args pe
        let k := CliQuote.limit extra ws
        let requested ← if k = 0 then ok none else
          run (coff selected) word (width table selected) none (ws.take (min Std.Usize.max (k+1)))
        let start ← Quoting.initial hostWindows msvc explicit gnu requested
        ok (selected, start)) =
        ok (d, (CliQuote.initial hostWindows msvc explicit gnu mode).map syntaxOf id) := by
  let _ : scan.Arity Unit := ⟨fun d w v => ok (table d w v)⟩
  let _ : scan.Darwin Unit := ⟨fun _ => ok darwin⟩
  let _ : scan.Emulation (Unit × τ) := engine
  let _ : bald_args_pe_gnu.Resolve (Unit × τ) := common
  let args := argsOf ws fits
  have all : ∀ w ∈ ws, wordOK word w := fun w mem => ⟨valid w mem, represents w (valid w mem)⟩
  have heq : args.val = ws.map word := by simp [args, argsOf]
  obtain ⟨pe, parsed, _⟩ := resolve o fallback ws word args heq separator (width table ∘ driver)
    (fun g x y => ⟨table (driver g) (word x) (y.map word), rfl, rfl⟩) edges
  refine ⟨parsed, ?_⟩
  dsimp only
  rw [pe, bind_ok, selection o args _ darwin rfl, bind_ok]
  let d := driver (grammar o (outcome o fallback (win o fallback word ws (width table ∘ driver))).isPe darwin)
  have ready := bounded (coff d) word (width table d) (separate d) hostWindows msvc explicit gnu ws fits all extra
  have paired := congrArg (fun result => result >>= fun a => ok (d, a)) ready
  simpa only [Bind.bind, Aeneas.Std.bind_assoc, bind_ok] using paired

end CliStartup
