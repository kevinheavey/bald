import MachoIncrClear

/-! Which writes a freed slot needs. The slot is 5..25, and the new image wrote 10..20. -/
open Aeneas Aeneas.Std Result bald_macho_incr_clear
namespace ClearSlotCases

def atom (shared : Bool) : bald_macho_incr_state.AtomState :=
  { key := 0#u64, addr := 100#u64, size := 20#u64, slot := 20#u64, out_sec := 0#u32, section_attrs := 0#u32,
    pinned := false, shared := shared, end_label := false }

/-- Whether clearing succeeds if only the given writes, of an address and a length, do. -/
def clears (shared begins : Bool) (allowed : List (Nat × Nat)) : Option Bool :=
  let fill (w : Std.U64 × Std.U64) : Result (core.result.Result Unit bald_failure.Failure) :=
    ok (if (w.1.val,w.2.val) ∈ allowed then .Ok () else .Err .DoesNotFit)
  match (clear_slot (BuiltinFnMut (Std.U64 × Std.U64) (core.result.Result Unit bald_failure.Failure)) (BuiltinFnOnce Std.U64 Bool)
      (BuiltinFnOnce Std.U64 Bool) (BuiltinFnOnce Std.U64 (Option Std.U64))
      (BuiltinFnOnce Unit ((Std.U64 × Std.U64) → Result (core.result.Result Unit bald_failure.Failure)))
      (atom shared) (.from [(10#u64,20#u64)] (by simp; scalar_tac)) (fun _ => ok begins) (fun _ => ok true)
      (fun _ => ok (some 5#u64)) (fun _ => ok fill)).match with
  | .ok (.Ok ()) => some true
  | .ok (.Err _) => some false
  | _ => none

/-- The bytes on both sides of the new ones are written. -/
def ClearLength := clears false false [(5,5),(20,5)]

/-- A shared atom stays unless the new image starts something at its address. -/
def ClearShared := clears true false []

end ClearSlotCases
