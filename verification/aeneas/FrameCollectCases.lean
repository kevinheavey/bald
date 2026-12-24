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

/-- Four CIEs. FDEs name the second and the fourth. -/
def pruned : Option (List Rec × List CieKey) :=
  let records := [record 0#u32 20#u32 0#u32 .Cie,record 20#u32 20#u32 1#u32 .Cie,record 40#u32 20#u32 2#u32 .Cie,
    record 60#u32 20#u32 3#u32 .Cie,record 80#u32 24#u32 1#u32 .Fde,record 104#u32 24#u32 3#u32 .Fde]
  let keys := [1#u32,2#u32,3#u32,4#u32].map fun n => (⟨Slice.from [] (by simp),some ⟨0#u32,n⟩,alloc.vec.Vec.new _⟩ : CieKey)
  if rs : records.length ≤ Usize.max then
    if ks : keys.length ≤ Usize.max then
      match (retain_live_cies ⟨Slice.from records rs⟩ ⟨Slice.from keys ks⟩).match with
      | .ok (rs,ks) => some (rs.val,ks.val)
      | _ => none
    else none
  else none

def FrameRetainKeys := pruned.map fun p => p.2.filterMap fun k => k.opaque.map (·.2.val)
def FrameRetainNumbers := pruned.map fun p => p.1.map (·.payload.val)

instance : Foreign Unit := ⟨Unit,Unit,Unit,fun _ => ok (),fun _ => ok ()⟩

def number : core.cmp.Eq Std.U32 := ⟨⟨fun a b => ok (decide (a = b)),fun a b => ok (decide (a ≠ b))⟩,fun _ => ok ()⟩

/-- Two files with the same CIE, each with an FDE: the CIE of each FDE, and the size. -/
def gathered : Option (List Nat × Nat) :=
  let one : alloc.vec.Vec Rec × alloc.vec.Vec Std.U32 :=
    (⟨Array.to_slice (Array.make 2#usize [record 0#u32 20#u32 0#u32 .Cie,record 20#u32 28#u32 0#u32 .Fde])⟩,
      ⟨Array.to_slice (Array.make 1#usize [7#u32])⟩)
  match (collect_serial number ⟨fun _ _ s => ok s⟩ (Array.to_slice (Array.make 2#usize [⟨0#u32,1#u32⟩,⟨1#u32,1#u32⟩]))
      ⟨Array.to_slice (Array.make 2#usize [one,one])⟩).match with
  | .ok (.Ok eh) => some (eh.frags.val.filterMap fun f => match f.kind with | .Fde c _ => some c.val | _ => none,eh.size.val)
  | _ => none

def FrameGatherOnce := gathered.map (·.1)
def FrameGatherEnd := gathered.map (·.2)

end FrameCollectCases
