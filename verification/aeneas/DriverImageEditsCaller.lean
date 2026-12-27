import Control_bald_output

/-!
The image-edit window in `bald_output::write_parallel`. The two results are
those of the section writer and the mapped dynamic addends. Neither needs to
succeed. This is normal control flow, ending at the auxiliary writer gate.
-/

open Aeneas.Control Control_bald_output

namespace DriverImageEdits.Caller

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private def boolArm (b : Bool) : Choice := .arm (if b then "true" else "false")

/-- Check the call, the construction and unpacking of the pair, and the
borrow of its second element. The fallback edge at bb40 is None only
because the sole named arm is Some. -/
private def wired (pc : Nat) (b : Block) : Bool :=
  match pc with
  | 0 => b.ops == [.assign "_3" "noretag move _2.0", .assign "_9" "copy (*_1._0)",
      .call "_8" "bald_output_image_edits::{bald_output_image_edits::ImageEdits}::any(move _9)"]
  | 5 => b.ops.take 2 == [.assign "_26" "core::option::Option::None {  }",
      .assign "_7" "(move _21, move _26)"]
  | 8 => b.ops.take 3 == [.assign "_4" "move _7.0.0", .assign "_5" "move _7.0.1",
      .assign "_6" "move _7.1"]
  | 39 => b.ops == [.assign "_57" "&_6",
      .call "_56" "core::option::{core::option::Option<T>}::as_ref<'10941, bald_output_image_edits::Prepared>(move _57)"]
  | 40 => b.exit == .switch (.variant "_56") [("core::option::Option::Some", 41)] (some 69)
  | _ => true

/-- The static route has neither authentication edits nor memtag globals.
The Option discriminant is that of the borrowed preparation result. -/
def view (any content dynamic : Bool) : View Nat where
  emit pc _ := [pc]
  stop pc := pc == 74 || pc == 95 || pc == 96
  onEdge pc choice := do
    let some (some block) := fn_image[pc]? | none
    guard (wired pc block)
    let expected ← match block.exit with
      | .jump _ => some Choice.jump
      | .switch (.value "move _8") .. => some (boolArm any)
      | .switch (.value "move _33") .. | .switch (.value "move _47") .. =>
          some (boolArm false)
      | .switch (.value "move _43") .. | .switch (.value "move _101") .. =>
          some (boolArm content)
      | .switch (.value "move _45") .. | .switch (.value "move _103") .. =>
          some (boolArm dynamic)
      | .switch (.variant "_56") .. => some (if any then .arm "core::option::Option::Some" else .other)
      | _ => none
    guard (choice == expected)
    return []

def direct (content dynamic : Bool) : List Nat :=
  [0, 1, 4, 5, 6, 7, 8, 9, 10, 23, 24] ++
    (if content then [25, 26] ++ (if dynamic then [27, 28, 29, 36] else [37]) else [38]) ++
    [39, 40, 69, 70, 71] ++ (if content then [72, 73, if dynamic then 74 else 95] else [96])

theorem bypass {any : Bool} (off : any = false) (content dynamic : Bool) :
    traces fn_image (view any content dynamic) 32 = some [direct content dynamic] := by
  subst any
  cases content <;> cases dynamic <;> rfl

/-- bb2 is the join with preparation. bb46 and bb49 are apply and
redigest. Only two successful results reach the auxiliary write arm. -/
theorem noEdits {any : Bool} (off : any = false) (content dynamic : Bool) :
    ∃ pcs, Returns fn_image (view any content dynamic) pcs ∧
      2 ∉ pcs ∧ 46 ∉ pcs ∧ 49 ∉ pcs ∧
      pcs.getLast? = some (if content && dynamic then 74 else if content then 95 else 96) := by
  refine ⟨direct content dynamic, ?_, ?_⟩
  · exact (traces_exact (bypass off content dynamic) _).mpr (List.mem_singleton.mpr rfl)
  · cases content <;> cases dynamic <;> decide

#print axioms bypass
#print axioms noEdits

end DriverImageEdits.Caller
