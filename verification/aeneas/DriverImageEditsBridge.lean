import DriverImageEditsControl
import DriverImageEditsCaller

/-! The ordinary static path through the image-edit window before the build ID.
The flags are those passed by bald-elf-finish for x86-64 without rewrite-endbr.
The caller view also requires no authentication or memtag edits. -/
open Aeneas.Control Control_bald_output_image_edits Control_bald_output
open bald_output_image_edits
namespace DriverImageEdits

/-- Interpret the local fragment of apply on the image. Argument _3 is out.
Only direct copies from self or recording to fresh locals have a frame rule.
Consume both the unit construction and the move into the return place.
Unsupported instructions (including every call) have no local interpretation. -/
def localResult (image : ByteArray) : List Op → Option (Unit × ByteArray)
  | [.assign "_111" "()", .assign "_0" "core::result::Result::Ok { _0: move _111 }"] =>
      some ((), image)
  | .assign dst src :: rest =>
      if dst ∈ ["_9", "_10", "_11", "_26", "_97"] ∧
          src ∈ ["copy _8.0", "copy _8.1", "copy _1.rewrite_endbr",
                 "copy _1.arm_exidx", "copy _1.arm_be8"] then
        localResult image rest
      else none
  | _ => none

/-- There is a return, and *every* returning execution is locally interpretable
and returns Ok(()) with the original slice, for arbitrary bytes and length. -/
theorem apply_frame (record : Bool) (image : ByteArray) :
    let run := Returns fn_apply (flags fn_apply ⟨record, false, false, false⟩)
    (∃ w, run w) ∧ ∀ w, run w → localResult image w = some ((), image) := by
  refine ⟨⟨unchanged, (apply_exact record _).mpr rfl⟩, ?_⟩
  intro w h
  rw [(apply_exact record w).mp h]
  rfl

/-- Feed the extracted predicate to write_parallel. Preserve both writer
outcomes through the gate, including the positions reached on failure.
Even a direct call to apply would leave the image unchanged. -/
theorem static_image (record content dynamic : Bool) (image : ByteArray) :
    let e : ImageEdits := ⟨record, false, false, false⟩
    ∃ bit pcs ops,
      e.any = Aeneas.Std.Result.ok bit ∧ bit = false ∧
      e.outside_code = Aeneas.Std.Result.ok false ∧
      Returns fn_image (Caller.view bit content dynamic) pcs ∧
      2 ∉ pcs ∧ 46 ∉ pcs ∧ 49 ∉ pcs ∧
      pcs.getLast? = some (if content && dynamic then 74 else if content then 95 else 96) ∧
      Returns fn_apply (flags fn_apply e) ops ∧ localResult image ops = some ((), image) ∧
      Returns fn_redigest (flags fn_redigest e) noRange := by
  obtain ⟨pcs, path, join, apply, redigest, gate⟩ :=
    Caller.noEdits (any := false) rfl content dynamic
  obtain ⟨⟨ops, returned⟩, frame⟩ := apply_frame record image
  exact ⟨false, pcs, ops, (disabled record).1, rfl, (disabled record).2, path, join, apply,
    redigest, gate, returned, frame ops returned, (redigest_exact _ rfl _).mpr rfl⟩

#print axioms apply_frame
#print axioms static_image

end DriverImageEdits
