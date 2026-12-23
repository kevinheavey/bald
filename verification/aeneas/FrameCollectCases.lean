import EhFrame

/-! Observations of the collector on two CIEs with one FDE each. -/
open Aeneas Aeneas.Std Result bald_eh_frame
namespace FrameCollectCases

def record (off len payload : Std.U32) (kind : RecKind) : Rec := ⟨off,len,payload,27#u8,kind⟩

def file : bald_input_types.InputSectionId := ⟨0#u32,1#u32⟩

def kept : Option Placed :=
  let run := do
    let (_,p) ← Placed.cie ⟨alloc.vec.Vec.new _,0#u64,0#usize,alloc.vec.Vec.new _⟩ file (record 0#u32 24#u32 0#u32 .Cie)
    let (_,p) ← Placed.fde p file (record 24#u32 28#u32 0#u32 .Fde)
    let (_,p) ← Placed.cie p file (record 52#u32 20#u32 1#u32 .RelativeCie)
    Placed.fde p file (record 72#u32 32#u32 1#u32 .Fde)
  match run.match with
  | .ok (true,p) => some p
  | _ => none

/-- The CIE of the last record. -/
def owner : Option Nat := do
  let f ← (← kept).frags.val.getLast?
  match f.kind with
  | .Fde c _ => some c.val
  | _ => none

def FrameCollectOffset := kept.map fun p => p.frags.val.map (·.out_off.val)
def FrameCollectNumber := owner
def FrameCollectOwner := owner

end FrameCollectCases
