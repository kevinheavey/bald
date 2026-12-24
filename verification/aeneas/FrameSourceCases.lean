import EhFrame

/-! A file with two symbols, in a section that the link drops and in one that it keeps. -/
open Aeneas Aeneas.Std Result bald_eh_frame
namespace FrameSourceCases
set_option linter.unusedVariables false

instance : Foreign Unit := ⟨Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit⟩
/-- The walk finds no record, and every section is empty. -/
instance : Calls Unit := ⟨fun d => d.default,ok ⟨false,false,false,false,false⟩,fun _ _ _ => ok (),
  fun _ _ _ _ o _ _ f => ok (.Ok (some ⟨.new _,.new _,0#usize⟩),o,f),fun _ _ _ _ _ _ _ => ok (),ok (),fun t _ _ _ _ _ _ _ _ => ok t,
  fun _ => ok (),fun _ _ => ok (.Ok (.new _)),fun _ _ => ok (.Ok (.Full (.new _))),fun _ _ => fail .panic,fun _ _ => fail .panic⟩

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

/-- What becomes of the functions of both symbols. -/
def FrameSourceOwn : Option (List Bool) := [0#u32,1#u32].mapM dropped

/-- Whether the link gets a plan of the header, if it asks for one and if it does not. -/
def FrameSectionPlan : Option (List Bool) := [true,false].mapM fun header =>
  match (parse_section header (.from [object] (by scalar_tac)) names (.from [.new _] (by scalar_tac)) ⟨0#u32,0#u32⟩ object ⟨true,false,true,false⟩).match with
  | .ok (.Ok (_,_,_,proof)) => some proof.isSome
  | _ => none

end FrameSourceCases
