import CliResolveRefines
import CliQuoteRefines
import CliArityRefines
import CliDarwinRefines

/-! Put the selector, the driver's grammar choice and the quoting pass
on the same argv. The Darwin override follows from the two grammars
on those words. Supply the remaining table searches. The proof covers
the driver-inference path without Wasm overrides. -/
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

variable {σ : Type} [CliWidths.Tables σ]

theorem realizes (d : Driver) (x : String) (y : Option String) :
    let _ : scan.Arity Unit := CliWidths.implementation
    scan.operand_count d (word x) (y.map word) = ok (CliWidths.table d (word x) (y.map word)) := by
  apply CliWidths.realizes _ _ _ (edges x)
  intro w mem
  cases y with
  | none => cases mem
  | some v => simp only [Option.map_some, Option.mem_def, Option.some.injEq] at mem; exact mem ▸ edges v

open CliCommon.Extracted CliWidths in
private theorem quoting (d : CliWidths.Driver) (w : String) (next : Option Str)
    (sep : w = "--rsp-quoting" ∨ w = "-rsp-quoting") :
    CliWidths.arity d (word w) next = 1#usize := by
  have ok : w.toByteArray.size ≤ Std.U32.max := by
    rcases sep with rfl | rfl <;> rw [U32.max_eq] <;> decide +kernel
  have hit : CliCommon.Extracted.lookup (toStr w ok) (catalogue (optional d)) = some .Required := by
    rcases sep with rfl | rfl <;> simp [CliCommon.Extracted.lookup, catalogue, identical]
  have literal : toStr w ok = toStr "--rsp-quoting" ∨ toStr w ok = toStr "-rsp-quoting" := by
    simpa only [identical] using sep
  have rules (x : Str) (h : x = toStr "--rsp-quoting" ∨ x = toStr "-rsp-quoting") :
      ((CliText.bytes x).head? = some 45#u8 ∧ 61#u8 ∉ CliText.bytes x) ∧ first d x = none := by
    rcases h with rfl | rfl <;> cases d <;> decide +kernel
  obtain ⟨raw, pass⟩ := rules _ literal
  rw [CliWidths.arity, represents w ok, ite_eq_left raw, pass, hit]
  rfl

/-- All dialects pass the separate response-file option through the prefix
rules and select exactly one operand before any table-dependent fallback. -/
theorem separate (d : Driver) : owns (coff d) (width CliWidths.table d) := by
  intro w next _ sep
  simp only [width, CliWidths.table, quoting _ w _ sep]
  decide +kernel

def darwin (ws : List String) :=
  CliDarwin.detect word (width CliWidths.table .Ld) (width CliWidths.table .Macho) ws

theorem detected (ws : List String) (fits : ws.length ≤ Std.Usize.max) :
    let _ : scan.Arity Unit := CliWidths.implementation
    scan.macho_options (argsOf ws fits) = ok (darwin ws) := by
  let _ : scan.Arity Unit := CliWidths.implementation
  exact CliDarwin.classify word _ _ separator
    (fun x y => ⟨_, realizes .Ld x y, rfl⟩)
    (fun x y => ⟨_, realizes .Macho x y, rfl⟩) _ ws (by simp [argsOf])

open CliGroups CliDarwin in
/-- Both interpretations must expose the same word as a head at the
same position. An equal spelling elsewhere cannot witness this fact. -/
theorem detected_iff (ws : List String) (fits : ws.length ≤ Std.Usize.max) :
    let _ : scan.Arity Unit := CliWidths.implementation
    scan.macho_options (argsOf ws fits) = ok true ↔
      ∃ k x, (k,x) ∈ indexed 0 (split (width CliWidths.table .Ld) ws).options ∧
        (k,x) ∈ indexed 0 (split (width CliWidths.table .Macho) ws).options ∧
        marker (word x) = true := by
  simp only [detected, ok.injEq, darwin, visible]

/-- The selected target determines the grammar used to skip operands.
In particular a GNU PE option can own a quoting word that the initial
GNU grammar would have treated as a separate flag. -/
theorem decide (o : Origin) (fallback : Target) (ws : List String)
    (fits : ws.length ≤ Std.Usize.max) (valid : ∀ s ∈ ws, s.toByteArray.size ≤ Std.U32.max)
    (hostWindows msvc explicit gnu : Bool) (extra : String → Bool) :
    let _ : scan.Arity Unit := CliWidths.implementation
    let _ : scan.Emulation Unit := engine
    let _ : bald_args_pe_gnu.Resolve Unit := common
    let args := argsOf ws fits
    let t := outcome o fallback (win o fallback word ws (width CliWidths.table ∘ driver))
    let d := driver (grammar o t.isPe (darwin ws))
    let mode := CliQuote.setting (coff d) (width CliWidths.table d) ws
    (personality fallback).overridden (program o) args = ok (personality t) ∧
      (do
        let pe ← scan.select_pe (origin o) args fallback.isPe
        let selected ← scan.selected_driver (origin o) args pe
        let k := CliQuote.limit extra ws
        let requested ← if k = 0 then ok none else
          run (coff selected) word (width CliWidths.table selected) none (ws.take (min Std.Usize.max (k+1)))
        let start ← Quoting.initial hostWindows msvc explicit gnu requested
        ok (selected, start)) =
        ok (d, (CliQuote.initial hostWindows msvc explicit gnu mode).map syntaxOf id) := by
  let _ : scan.Arity Unit := CliWidths.implementation
  let _ : scan.Emulation Unit := engine
  let _ : bald_args_pe_gnu.Resolve Unit := common
  let args := argsOf ws fits
  have all : ∀ w ∈ ws, wordOK word w := fun w mem => ⟨valid w mem, represents w (valid w mem)⟩
  have heq : args.val = ws.map word := by simp [args, argsOf]
  obtain ⟨pe, parsed, _⟩ := resolve o fallback ws word args heq separator (width CliWidths.table ∘ driver)
    (fun g x y => ⟨_, realizes (driver g) x y, rfl⟩) edges
  refine ⟨parsed, ?_⟩
  dsimp only
  rw [pe, bind_ok, selection o args _ (darwin ws) (detected ws fits), bind_ok]
  let d := driver (grammar o (outcome o fallback (win o fallback word ws (width CliWidths.table ∘ driver))).isPe (darwin ws))
  have ready := bounded (coff d) word (width CliWidths.table d) (separate d) hostWindows msvc explicit gnu ws fits all extra
  have paired := congrArg (fun result => result >>= fun a => ok (d, a)) ready
  simpa only [Bind.bind, Aeneas.Std.bind_assoc, bind_ok] using paired

end CliStartup
