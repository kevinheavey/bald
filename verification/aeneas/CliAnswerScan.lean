import CliAnswer.Funs
import CliControlShipped

/-! The COFF reply uses the parser's selected driver for each control scan.
Reuse the scan theorem for the driver extraction on the same argument slice. -/
open Aeneas Aeneas.Std Result CliStartup
open Aeneas.Std.core.iter.traits.iterator
namespace CliAnswer
open CliAnswer.bald_driver_options

local instance : CliWidths.Tables CliShipped.Release := CliShipped.released
local instance : _root_.bald_driver_options.scan.Arity Unit := CliWidths.implementation

variable {D P : Type} (choose : core.ops.function.FnOnce D Unit Driver)
  (want : core.ops.function.Fn P Str Bool)

private def fixed (driver : Driver) : core.ops.function.FnOnce D Unit _root_.bald_driver_options.Driver :=
  ⟨fun _ _ => ok (grammar driver)⟩

private theorem selected (d : D) (driver : Driver) (uses : choose.call_once d () = ok driver)
    (n : Std.Usize) :
    scan.control_driver choose n d = ok (if n.val ≤ 1 then .Native else driver) := by
  unfold scan.control_driver
  by_cases short : n.val ≤ 1 <;> simp [short, uses]

private theorem selectedGrammar (d : D) (driver : Driver) (n : Std.Usize) :
    _root_.bald_driver_options.scan.control_driver (fixed driver) n d =
      ok (grammar (if n.val ≤ 1 then .Native else driver)) := by
  unfold _root_.bald_driver_options.scan.control_driver
  by_cases short : n.val ≤ 1 <;> simp [short, fixed, grammar]

theorem same (args : Slice Str) (d : D) (p : P) (driver : Driver)
    (uses : choose.call_once d () = ok driver) :
    scan.controls choose want args d p =
      _root_.bald_driver_options.scan.controls (fixed driver) want args d p := by
  simp only [scan.controls, _root_.bald_driver_options.scan.controls, selected choose d driver uses,
    selectedGrammar, bind_ok, scan.Options.new]
  rfl

abbrev groups :=
  scan.Options.Insts.CoreIterTraitsIteratorIteratorPairSharedArgStrSharedASliceSharedArgStr

abbrev project :=
  scan.controls.closure_2.Insts.CoreOpsFunctionFnMutTuplePairShared0StrShared1SliceShared2StrOptionShared3Str
    choose want

def visible (driver : Driver) (key : Str → Bool) (ws : List String) : List Str :=
  (CliControl.heads (width CliWidths.table (grammar driver)) (key ∘ word) ws).map word

theorem scanVisible (d : D) (p : P) (ws : List String) (fits : ws.length ≤ Std.Usize.max)
    (driver : Driver) (key : Str → Bool)
    (bound : ∀ x ∈ ws, x.toByteArray.size ≤ Std.U32.max)
    (uses : choose.call_once d () = ok driver)
    (tested : ∀ x ∈ ws, want.call p (word x) = ok (key (word x))) :
    ∃ it, scan.controls choose want (argsOf ws fits) d p = ok it ∧
      CliControl.Filtered groups (project choose want) it (visible driver key ws) := by
  rw [same choose want _ d p driver uses]
  have call : ∀ x, ∀ h : x ∈ ws, want.call p (toStr x (bound x h)) = ok (key (toStr x (bound x h))) := by
    intro x mem
    rw [← represents x (bound x mem)]
    exact tested x mem
  obtain ⟨it, start, trace⟩ :=
    CliShipped.controls (fixed driver) want d p ws fits (grammar driver) key bound (fun _ => rfl) call
  exact ⟨it, start, trace⟩

end CliAnswer
