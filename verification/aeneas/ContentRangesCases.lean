import OutputContentValidate

/-! Two jobs of four bytes, and the section at 16 that should hold them. -/
open Aeneas Aeneas.Std Result bald_output_content_validate bald_output_apply_types
open bald_layout_merge_types (OutputSection)
namespace ContentRangesCases

instance : Foreign Unit := ⟨Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit⟩
instance : ForeignCalls Unit := ⟨fun _ _ => ok (.Err ()), fun _ _ => ok 0#u64⟩

private def jobs (a b : Std.Usize) : Slice Job :=
  .from [⟨⟨0#u32, 0#u32⟩, ⟨a, 4#usize⟩, 0#u64⟩, ⟨⟨0#u32, 1#u32⟩, ⟨b, 4#usize⟩, 0#u64⟩] (by simp; scalar_tac)

private def output : OutputSection :=
  ⟨.from [] (by simp), 0#u64, 1#u32, none, 1#u64, 8#u64, 0#u64, 0#u64, 0#u64, 16#u64, 0#u16, 0#u16, (), false, (), ()⟩

private def accepts (r : Result (core.result.Result Unit anyhow.Error)) : Option Bool :=
  match r.match with
  | .ok (.Ok _) => some true
  | .ok (.Err _) => some false
  | _ => none

private def ranges (a b : Std.Usize) := accepts (validate_jobs .alone (jobs a b) none 24#usize)
private def spans (a b : Std.Usize) :=
  accepts (validate_spans .alone (jobs a b) (.from [⟨0#u32, 0#u32, 2#u32⟩] (by simp; scalar_tac)) (.from [output] (by simp; scalar_tac)) 24#usize)

/-- Side by side, with a byte that both write, and past the end. -/
def RangeApart : List (Option Bool) := [ranges 16#usize 20#usize, ranges 16#usize 19#usize, ranges 16#usize 21#usize]

/-- In the section, before it, and past its end. -/
def RangePlaced : List (Option Bool) := [spans 16#usize 20#usize, spans 15#usize 20#usize, spans 16#usize 21#usize]

private def places (offset : Std.U64) :=
  match (placed_job ⟨0#u32, 0#u32⟩ offset 4#u64 output ⟨32#usize⟩).match with
  | .ok (.Ok job) => some (job.output.start.val, job.output.len.val, job.addr.val)
  | _ => none

/-- At the end of the section, and past it. -/
def JobPlaced : List (Option (Nat × Nat × Nat)) := [places 4#u64, places 5#u64]

end ContentRangesCases
