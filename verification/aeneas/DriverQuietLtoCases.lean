import ElfLtoDiagnostics

/-! Fail every foreign operation. Switching the names test around
exposes the first cold operation, even for a static GNU executable. -/
open Aeneas Aeneas.Std Result bald_elf_lto_diagnostics
namespace DriverQuietLtoCases
local instance : Foreign Unit := by constructor <;> intros <;> exact Unit
local instance : Calls Unit := by constructor <;> intros <;> exact fail .panic

def resolution : bald_resolve_types.Resolution (σ := Unit) := by
  repeat' first | exact () | exact none | exact false | exact [] | exact 0#usize | exact alloc.vec.Vec.new _ | constructor!

def observe (names : Slice (bald_script_name.Name (σ := Unit))) : Bool :=
  match (check () resolution (Slice.new _) names none
      ⟨false,.Default,.Fail,false,false,Slice.new _⟩).match with
  | .ok (.Ok ()) => true
  | _ => false

def QuietNames := [observe (Slice.new _),observe (Slice.from [()] (by scalar_tac))]
end DriverQuietLtoCases
