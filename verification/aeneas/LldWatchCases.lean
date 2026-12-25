import ResolveExtractWorklist

/-! Watching a selection like ld.lld's, and what a link decides when one ends. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_worklist bald_resolve_extract_worklist.bald_resolve_extract_chosen
namespace LldWatchCases

/-- A name is its key, and whether archives list it several times. A table says whether names are defined. -/
instance : Foreign Unit := by
  constructor
  case type4 => exact Bool
  case type5 => exact Std.Usize × Bool
  all_goals exact Unit

instance : Calls Unit := by
  constructor
  case function1 => exact fun a _ => ok a.1
  -- A store fails unless the flag gets the value that its cell says.
  case function2 => exact fun a v _ => if v == a.2 a.1 then ok () else fail .panic
  case function9 => exact fun n => ok n.ordinal.1
  case function10 => exact fun n => ok n.ordinal.2
  case function11 => exact fun _ => ok false
  case function12 => exact fun _ (defined : Bool) => ok (if defined then .Real else .None)
  all_goals intros
  all_goals first | exact ok () | exact ok ⟨[]⟩ | exact ok (false,id)

/-- Any value will do for what the functions don't read. -/
macro "plain" : tactic => `(tactic| (constructor <;> first
  | exact () | exact none | exact false | exact alloc.vec.Vec.new _ | exact ⟨[]⟩ | exact 0#u32 | exact 0#usize | exact (false,id) | exact .Speculative))

def chosen : Chosen (σ := Unit) := by plain

def value {T : Type} (r : Result T) : Option T := match r.match with | .ok x => some x | _ => none
def yes : core.ops.function.FnOnce Bool Unit Bool := ⟨fun b _ => ok b⟩

def order : DrainOrder (σ := Unit) → String
  | .Speculative => "guess"
  | .Scan _ => "scan"
  | .LldDepthFirst => "depth"
  | .LldWatched => "watched"

def FirstOrder := [(true,true),(true,false),(false,true),(false,false)].map fun (lld,compact) =>
  (value (initial_choice (σ := Unit) lld compact)).map fun (c : Chosen (σ := Unit)) => (order c.order,c.restart_on_conflict)

/-- An archive in several tables that is small. -/
def ScansFirst := value (restarts.Known.scans_first yes yes ⟨false,false,false,false,true⟩ false false)

def Compact := value (restarts.Known.compact ⟨true,false,true,false,false⟩ false false)

def EarlyStop := [value (restarts.stops_early yes false true false),value (restarts.stops_early yes false false true)]

/-- A pick while the last member is 5, and 3 was loaded for the name 7 that several members define: the conflict and what is remembered. -/
def pick (key : Std.Usize) (several : Bool) (member : Std.Usize) (defined : Bool) : Option (Bool × Option Nat × List (Nat × Nat)) :=
  let entry : bald_resolve_extract_queue.QueueEntry (σ := Unit) := ⟨⟨(key,several),()⟩,none,(),false,false,false,false,false,false,false,false⟩
  (value (Chosen.note_lld_pick { chosen with order := .LldWatched, last_lld_load := some 5#usize, lld_picks := ⟨[(7#usize,3#usize)]⟩ }
    defined entry member)).map fun c => (c.lld_conflict.1,c.last_lld_load.map (·.val),c.lld_picks.entries.map fun (k,m) => (k.val,m.val))

def PickBack := [pick 1#usize false 5#usize false,pick 1#usize false 4#usize false]
def PickDefined := [pick 8#usize true 6#usize false,pick 8#usize true 6#usize true,pick 7#usize true 6#usize false]

/-- Whether a member that defines the name 7 ends without a conflict. -/
def defines (member : Std.Usize) : Bool :=
  let rows := Array.make 1#usize [some (⟨(7#usize,true),()⟩ : bald_resolve_lazy_table.EntryRef (σ := Unit))]
  (value (Chosen.note_lld_definitions { chosen with lld_conflict := (false,id), lld_picks := ⟨[(7#usize,3#usize)]⟩ } member
    ((Array.make 1#usize [.Def (Slice.new _)]).to_slice,Slice.new _,rows.to_slice))).isSome

def DefinesPicked := [defines 3#usize,defines 4#usize]

/-- A selection whose only trouble is a conflict for ld.lld. -/
def conflict (order : DrainOrder (σ := Unit)) : Chosen (σ := Unit) :=
  { chosen with order, restart_on_conflict := true, lld_conflict := (true,id) }

def NeedsRestart := [value (conflict .LldWatched).needs_restart,value (conflict .Speculative).needs_restart]
def EndsStep := [value (restarts.ends chosen false),value (restarts.ends chosen true),value (restarts.ends (conflict .LldWatched) true)]
/-- A selection that released references of a library that it needs. -/
def MayStand := [value (restarts.may_stand { chosen with released_needed := true } true),value (restarts.may_stand { chosen with released_needed := true } false)]
def ReplaysLld := [value (restarts.replays_lld (conflict .LldWatched) false),value (restarts.replays_lld chosen true)]
def ReplaysGnu := [value (restarts.replays_gnu yes chosen false false),value (restarts.replays_gnu yes chosen false true)]
def LateOrder := [value (restarts.out_of_order yes { chosen with released_late := true } false),value (restarts.out_of_order yes { chosen with released_late := true } true)]

/-- Three reports, of which the first is from before the attempt. -/
def ForgetReports : Option (Option (List Nat)) :=
  let report (file : Std.U32) : bald_resolve_extract_types.WhyExtract := ⟨file,.CommandLine,Slice.new _⟩
  (value (forget_attempt (σ := Unit) () false (some (alloc.vec.Vec.from [report 4#u32,report 5#u32,report 6#u32] (by simp; scalar_tac))) 1#usize)).map
    fun why => why.map fun kept => kept.val.map fun w => UScalar.val (show Std.U32 from w.member)

end LldWatchCases
