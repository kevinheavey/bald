import FrameRooms
import FrameRoom
import Evaluate

/-! The unwind records of one function, in a layout that has `.text`. -/
open Aeneas Aeneas.Std Result bald_layout_unwind
open bald_layout_script_types (EhFrames)
namespace FrameRoomExample
open FrameRooms (World Has)
open bald_layout_dyn.bald_layout_script_types (OutSecs)
open LayoutSeats (text)

def frames : EhFrames := ⟨1#u32,3#u8,(.from [⟨⟨0#u32,2#u32⟩,0#u32,24#u32,0#u64,.Cie 0#u32⟩,⟨⟨0#u32,2#u32⟩,24#u32,24#u32,24#u64,.Fde 0#u32 0x1b#u8⟩] (by simp; scalar_tac) : alloc.vec.Vec _),
  52#u64,1#usize,0#u64,.new _,false,.All,none,none,.Gnu,false,false⟩

/-- Another count of functions replaces the first, and the table has 12 bytes and 8 for each function. -/
theorem size_example : ∃ eh n, settle frames (some 2#usize) = ok eh ∧ eh.fde_count = 2#usize ∧ table_size eh = ok n ∧ n.val = 28 := by
  obtain ⟨eh,run,count,table,_,_,wide,_⟩ := FrameRoom.settle_exact frames (some 2#usize) (by simp [frames])
  obtain ⟨n,size,is⟩ := FrameRoom.table_size_exact eh table (by rw [count]; decide)
  rw [count,wide] at is
  exact ⟨eh,n,run,count,size,is⟩

def text_ : Slice Std.U8 := .from [46#u8,116#u8,101#u8,120#u8,116#u8] (by simp; scalar_tac)
def nothing : OutSecs := ⟨false,.new _,[],⟨[]⟩⟩
run_def before : bald_layout_dyn.bald_layout_script_types.OutSecs.get_payload_sec nothing text_ 6#u64 1#u32

/-! Bald looks at the number of names, for which the evaluator has to be told that it fits a `usize`. So each step gets the equation that it needs. -/
theorem counted {out : OutSecs} {n : Std.Usize} (h : out.by_name.length = n.val) : bald_layout_dyn.hashbrown_1.map.HashMap.len (S := bald_layout_dyn.rustc_hash.FxBuildHasher)
    bald_layout_dyn.allocator_api2.stable.alloc.global.Global.Insts.Allocator_api2StableAllocAllocator out.by_name = ok n := by
  unfold bald_layout_dyn.hashbrown_1.map.HashMap.len
  refine congrArg ok (UScalar.eq_of_val_eq ?_)
  rw [Usize.ofNatCore_val_eq,h]
  scalar_tac
run_def records : bald_layout_dyn.bald_layout_script_types.own_sections.frames before.2 1#u32 52#u64 8#u64 using counted (out := before.2) (n := 1#usize) rfl
run_def table : bald_layout_dyn.bald_layout_script_types.own_sections.frame_index records.2 20#u64 using counted (out := records.2) (n := 2#usize) rfl


open Lean Meta Elab Tactic Evaluate in
/-- `run_ok` with equations for the calls that have been run already. -/
local elab "run_with " given:term,+ : tactic => withMainContext do
  let goal ← getMainGoal
  let some (_,m,r) := (← instantiateMVars (← goal.getType)).eq? | throwError "no equation"
  let rules ← given.getElems.toList.mapM fun t => do
    let p ← instantiateMVars (← Tactic.elabTerm t none)
    let type ← instantiateMVars (← inferType p)
    let some (_,call,_) := type.eq? | throwError "no equation"
    return (call.getAppFn.constName!,type,p)
  have := ← Run.new rules
  let (v,p) ← Evaluate.result (← sizes) m
  unless ← isDefEq r v do throwError "The result is{indentExpr v}"
  goal.assign p
  replaceMainGoal []

theorem attached : attach_eh_frame (σ := World) before.2 frames true false false none = ok ((some records.1.1,some table.1),table.2,frames) := by run_with records_run, table_run

theorem names : PayloadSections.Names before.2 := by
  intro n i at_
  have at_ : (([(text_,(0#u32 : Std.U32))] : List (Slice Std.U8 × Std.U32)).find? (·.1 = n)).map (·.2) = some i := at_
  by_cases same : text_ = n
  · simp only [List.find?_cons,same,decide_true,Option.map_some,Option.some.injEq] at at_
    subst at_ same
    exact ⟨_,rfl,rfl⟩
  · simp [same] at at_

/-- Bald makes both sections behind `.text`: 52 bytes of records, and a table of 20 bytes. -/
theorem rooms_example : ∃ after ids, attach_eh_frame (σ := World) before.2 frames true false false none = ok (ids,after,frames) ∧ Has before.2 after frames ids ∧ ids = (some 1#u32,some 2#u32) ∧ after.secs.val.map (·.size.val) = [0,52,20] :=
  ⟨_,_,attached,FrameRooms.rooms rfl names (by decide +kernel) (fun k s at_ => by
      match k with
      | 0 => cases at_; exact (by decide +kernel : text_.val ≠ text ".eh_frame")
      | k+1 => cases at_) (by decide +kernel) attached,rfl,by decide +kernel⟩

#print axioms size_example
#print axioms rooms_example
end FrameRoomExample
