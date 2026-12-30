import EhFrame
import ForeignFields

/-! A file with two symbols, in a section that the link drops and in one that it keeps. -/
open Aeneas Aeneas.Std Result bald_eh_frame
namespace FrameSourceCases
set_option linter.unusedVariables false

instance : Foreign Unit := by constructor <;> exact Unit

deriving instance Inhabited for bald_resolve_types.ProvideActivation

/-- An empty value of a field that no case reads. -/
macro "nothing" : tactic => `(tactic| first
  | exact false
  | exact Slice.new _
  | exact alloc.vec.Vec.new _
  | exact none
  | exact 0#u8
  | exact 0#u16
  | exact 0#u32
  | exact 0#usize
  | exact 0#u64
  | exact ()
  | exact ⟨[]⟩
  | exact toStr ""
  | exact Array.repeat _ 0#u32
  | exact default)

/-- The placement of a section in `.eh_frame`, and that of a dropped one. -/
def table : bald_layout_placement.Placement := ⟨bald_layout_placement.EH_FRAME_SEC,0#u64⟩
def gone : bald_layout_placement.Placement := ⟨bald_layout_placement.DROPPED,0#u64⟩

/-- An output section without records. -/
def empty : bald_layout_script_types.EhFrames := by
  constructor
  case table => exact .Unique
  case input => exact .None
  all_goals nothing

/-- The walk finds no record and every section is empty. -/
instance : Calls Unit := by
  constructor
  foreign_fn Box.Insts.CoreDefaultDefault.default => fun d => d.default
  foreign_fn P.Insts.CoreOpsFunctionFnOnceTupleBox.call_once => fun _ x _ => x
  foreign_fn bald_eh_frame_collect.Found.Insts.CoreDefaultDefault.default => ok ⟨false,false,false,false,false⟩
  foreign_fn bald_eh_frame_collect.collect_serial => fun _ _ _ _ => ok (.Ok empty)
  foreign_fn bald_eh_frame_collect.parallel.collect_parallel => fun _ _ _ _ _ => ok (.Ok empty)
  foreign_fn Tuple.Insts.Bald_eh_frame_collectWalkObserverTuple.fde => fun _ _ _ => ok ()
  foreign_fn bald_eh_frame_collect.walk.records => fun _ _ _ _ o _ _ f => ok (.Ok (some ⟨.new _,.new _,0#usize⟩),o,f)
  foreign_fn bald_eh_frame_convert.prepare => fun _ eh => ok (.Ok (),eh)
  foreign_fn bald_input_types.ObjectFile.section_bytes => fun _ _ => ok (.Ok (.new _))
  foreign_fn bald_input_types.ObjectFile.relas_for => fun _ _ => ok (.Ok (.Full (.new _)))
  foreign_fn bald_parallel_write.par_flatten => fun _ parts => if h : (parts.val.map (·.val)).flatten.length ≤ Std.Usize.max then ok (.from _ h) else fail .panic
  all_goals intros; exact fail .panic

def names : bald_resolve_types.Resolution := by
  constructor
  case shards => exact ⟨alloc.vec.Vec.new _,none⟩
  all_goals nothing

def object : bald_input_types.ObjectFile := by
  constructor
  case symbols => exact .from [⟨0#u32,3#u8,0#u8,1#u16,0#u64,0#u64⟩,⟨0#u32,3#u8,0#u8,2#u16,0#u64,0#u64⟩] (by scalar_tac)
  all_goals nothing

/-- Section 1 is dropped and section 2 is kept. -/
def source : Source :=
  ⟨.new _,names,.new _,0#u32,object,.from [⟨0#u32,0#u64⟩,⟨0#u32,0#u64⟩,⟨7#u32,0#u64⟩] (by scalar_tac),.new _,.Full (.new _)⟩

def dropped (s : Std.U32) : Option Bool := match (Source.Insts.Bald_eh_frame_runsLiveTargets.own source s).match with
  | .ok o => o
  | _ => none

/-- The key of a header whose relocation is at 12, 8 bytes into it, has type 9 and names symbol 1. -/
def FrameKeyPlace : Option (List Nat) :=
  let s : Source := {source with
    obj := {object with first_global := 2#usize}, data := .from (List.replicate 24 0#u8) (by scalar_tac),
    relas := .Full (.from [⟨12#u64,4294967305#u64,5#i64⟩] (by scalar_tac))}
  match (Source.Insts.Bald_eh_frame_collectWalkInputCieKey.key s 4#usize 24#usize 0#usize 1#usize).match with
  | .ok (.Ok k) => some (k.bytes.val.length :: k.relocs.val.map (·.1.val))
  | _ => none

/-- What becomes of the functions of both symbols. -/
def FrameSourceOwn : Option (List Bool) := [0#u32,1#u32].mapM dropped

/-- Whether the link gets a plan of the header, if it asks for one and if it does not. -/
def FrameSectionPlan : Option (List Bool) := [true,false].mapM fun header =>
  match (parse_section header (.from [object] (by scalar_tac)) names (.from [.new _] (by scalar_tac)) ⟨0#u32,0#u32⟩ object ⟨true,false,true,false⟩).match with
  | .ok (.Ok (_,_,_,proof)) => some proof.isSome
  | _ => none

/-- Where the `.eh_frame` input sections of two files are. -/
def FrameOutputPlaces : Option (List (Nat × Nat)) :=
  match (input_sections .alone (.from [.from [table,gone] (by scalar_tac),.from [gone,table] (by scalar_tac)] (by scalar_tac))).match with
  | .ok v => some (v.val.map fun s => (s.file.val,s.section.val))
  | _ => none

def record : bald_eh_frame_collect.Rec := ⟨0#u32,24#u32,0#u32,27#u8,.Cie⟩

/-- How many records two sections have. -/
def FrameOutputCount : Option Nat :=
  match (gather (.from [⟨0#u32,0#u32⟩,⟨0#u32,1#u32⟩] (by scalar_tac)) (.from [
      .Ok (.from [record,record] (by scalar_tac),.new _,⟨false,false,false,false,false⟩,none),
      .Ok (.from [record] (by scalar_tac),.new _,⟨false,false,false,false,false⟩,none)] (by scalar_tac)) false).match with
  | .ok (.Ok g) => some g.records.val
  | _ => none

def header : bald_elf_abi.Shdr := by constructor <;> nothing

/-- The size of an output section without records, whose one input has no terminator. -/
def FrameOutputSize : Option Nat :=
  match (describe .alone () (.from [{object with sections := .from [header] (by scalar_tac)}] (by scalar_tac)) (.from [⟨0#u32,0#u32⟩] (by scalar_tac)) ⟨true,false,false,false⟩ ⟨false,false,false,false,false⟩ none empty).match with
  | .ok (.Ok (),eh) => some eh.size.val
  | _ => none

/-- Whether a link without inputs has a plan of the header, as GNU ld and as LLD. -/
def FrameOutputPlan : Option (List Bool) := [false,true].mapM fun lld =>
  match (collect_with_policy .alone () (.new _) names (.new _) ⟨lld,false,true,false⟩).match with
  | .ok (.Ok eh) => some eh.header_proof.isSome
  | _ => none

/-- Whether a section gets a plan of the header, if the link tracks one and if it does not. -/
def FrameWholeLinkTrack : Option (List Bool) := [true,false].mapM fun track =>
  match (parse_tracked track (.from [object] (by scalar_tac)) names (.from [.new _] (by scalar_tac)) ⟨0#u32,0#u32⟩ object ⟨false,false,true,false⟩).match with
  | .ok (.Ok (_,_,_,proof)) => some proof.isSome
  | _ => none

/-- The width in bytes of a code address with an `R_X86_64_PC32` relocation. -/
def FrameTrackWidth : Option Nat :=
  match (bald_eh_frame_plan.direct 62#u16 2#u32 27#u8 false).match with
  | .ok w => some w.val
  | _ => none

/-- A plan without FDEs. -/
def plan : bald_eh_frame_policy.HeaderPlanBuilder := ⟨0#usize,.new _,⟨0#usize,none⟩,false,false,false⟩

/-- How many runs a link has, if one section has one. -/
def FramePlanSpans : Option Nat :=
  match (bald_eh_frame_policy.HeaderPlanBuilder.append plan {plan with count := 1#usize, spans := .from [⟨3#usize,4#u64,9#u64⟩] (by scalar_tac)}).match with
  | .ok h => some h.spans.val.length
  | _ => none

end FrameSourceCases
