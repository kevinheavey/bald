import DriverImageEdits
import Control_bald_output_image_edits

/-!
Normal ULLBC control for crates/bald-output-image-edits/src/lib.rs.
Use scripts/aeneas-control.sh's frontend --ullbc on bald-output-image-edits
and control_program on the following manifest (also selects the two predicates
for comparison with the functional extraction).

output-image-edits any bald_output_image_edits::{bald_output_image_edits::ImageEdits}::any
output-image-edits outside bald_output_image_edits::{bald_output_image_edits::ImageEdits}::outside_code
output-image-edits apply bald_output_image_edits::{bald_output_image_edits::ImageEdits}::apply
output-image-edits prepare bald_output_image_edits::{bald_output_image_edits::ImageEdits}::prepare
output-image-edits redigest bald_output_image_edits::{bald_output_image_edits::ImageEdits}::redigest
-/
open Aeneas.Control Control_bald_output_image_edits bald_output_image_edits
namespace DriverImageEdits

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Only resolve a switch fed directly by a copy of an ImageEdits field.
Keep every edge of unrecognized switches and every operation, including drops. -/
def flags (p : Program) (e : ImageEdits) : View Op where
  emit _ b := b.ops
  onEdge pc edge := do
    let some (some b) := p[pc]? | return []
    let .switch (.value operand) _ _ := b.exit | return []
    let some (.assign dst src) := b.ops.getLast? | return []
    if operand != "move " ++ dst then return []
    let bit := match src with
      | "copy _1.rewrite_endbr" => some e.rewrite_endbr
      | "copy _1.arm_exidx" => some e.arm_exidx
      | "copy _1.arm_be8" => some e.arm_be8
      | _ => none
    let some value := bit | return []
    if edge == .arm (toString value) then return [] else none

def targets (e : ImageEdits) (pc : Nat) : List (Option Nat) :=
  (Aeneas.Control.next fn_apply (flags fn_apply e) (some pc, [])).map Prod.fst

/-- Each guard selects exactly one edge. The true arms enter the rewrite,
index and byte-swap paths even though the frame theorem only needs false. -/
theorem apply_guards (e : ImageEdits) :
    targets e 0 = [some (if e.rewrite_endbr then 1 else 18)] ∧
    targets e 18 = [some (if e.arm_exidx then 19 else 65)] ∧
    targets e 65 = [some (if e.arm_be8 then 66 else 71)] := by
  rcases e with ⟨_, a, b, c⟩
  refine ⟨?_, ?_, ?_⟩
  · cases a <;> rfl
  · cases b <;> rfl
  · cases c <;> rfl

/-- In apply, _8 is the recording pair. The image is the mutable slice _3.
Even taking a reference to the slice would introduce another operation. -/
def unchanged : List Op :=
  [.assign "_9" "copy _8.0", .assign "_10" "copy _8.1",
   .assign "_11" "copy _1.rewrite_endbr", .assign "_26" "copy _1.arm_exidx",
   .assign "_97" "copy _1.arm_be8", .assign "_111" "()",
   .assign "_0" "core::result::Result::Ok { _0: move _111 }"]

def noRange : List Op :=
  [.assign "_3" "copy _1.arm_exidx", .assign "_0" "core::option::Option::None {  }"]

theorem apply_exact (record : Bool) (w : List Op) :
    Returns fn_apply (flags fn_apply ⟨record, false, false, false⟩) w ↔
      w = unchanged := by
  have h : traces fn_apply (flags fn_apply ⟨false, false, false, false⟩) 6 =
      some [unchanged] := by decide +kernel
  have eq : flags fn_apply ⟨record, false, false, false⟩ =
      flags fn_apply ⟨false, false, false, false⟩ := rfl
  rw [eq, traces_exact h, List.mem_singleton]

theorem redigest_exact (e : ImageEdits) (off : e.arm_exidx = false) (w : List Op) :
    Returns fn_redigest (flags fn_redigest e) w ↔ w = noRange := by
  rcases e with ⟨_, a, b, c⟩
  change b = false at off
  subst b
  cases a <;> cases c <;>
    apply Iff.trans (traces_exact (budget := 4) (table := [noRange]) (by rfl) w) <;>
    exact List.mem_singleton

#print axioms apply_guards
#print axioms apply_exact
#print axioms redigest_exact

end DriverImageEdits
