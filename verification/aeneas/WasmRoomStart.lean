import WasmRoom
import PartialLoop

/-! Data starts at address 0 only if a loader places it there or nothing has an address. -/
open Aeneas Aeneas.Std Result bald_wasm_room PartialLoop
namespace WasmRoomStart

/-- **No null address.** `addressed` says whether something needs an address. -/
theorem start_ok {F : Type} (inst : core.ops.function.FnOnce F Unit Bool) (base stack : Option Std.U64) (addressed : F) :
    Gives (data_start inst base stack addressed) fun n => (∀ b, base = some b → n = b) ∧ (n.val = 0 → base = none → inst.call_once addressed () = ok false) := by
  unfold data_start
  refine Gives.step fun o either => Gives.step fun start known => ?_
  have known : core.option.Option.unwrap_or o 1024#u64 = start := by simpa [lift] using known
  have given_ : ∀ b, base = some b → start = b := by
    rintro b rfl
    have : some b = o := by simpa [core.option.Option.or] using either
    rw [← known, ← this]; rfl
  split
  · cases base with
    | some b => exact Gives.ret ⟨given_, fun _ e => (by cases e)⟩
    | none =>
      show Gives (do let b1 ← inst.call_once addressed (); if b1 then ok 16#u64 else ok 0#u64) _
      refine Gives.step fun b asked => ?_
      cases b with
      | true => exact Gives.ret ⟨fun _ e => (by cases e), fun zero _ => absurd zero (by decide)⟩
      | false => exact Gives.ret ⟨fun _ e => (by cases e), fun _ _ => asked⟩
  next other => exact Gives.ret ⟨given_, fun zero _ => absurd (UScalar.eq_of_val_eq zero) other⟩

#print axioms start_ok
end WasmRoomStart
