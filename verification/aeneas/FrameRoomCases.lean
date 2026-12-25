import LayoutUnwind

/-! Observations of the size of a search table for three functions: narrow, with wide distances, and without rows. Then the sections of those
unwind records. -/
open Aeneas Aeneas.Std Result bald_layout_unwind bald_eh_frame_policy
namespace FrameRoomCases

def frames (table : Table) (wide : Bool) : bald_layout_script_types.EhFrames :=
  ⟨1#u32,3#u8,alloc.vec.Vec.new _,96#u64,3#usize,0#u64,alloc.vec.Vec.new _,wide,table,none,none,.Gnu,false,false⟩

def size (table : Table) (wide : Bool) : Nat := match (table_size (frames table wide)).match with
  | .ok n => n.val
  | _ => 0

def FrameRoomRows := [size .All false,size .Unique true,size .Omit false]

instance : Foreign Unit := ⟨Unit⟩
/-- Each request adds a section with the requested name. -/
instance : Calls Unit where
  function0 _ x := ok x
  function1 out n flags kind := do
    let secs ← out.secs.push ⟨n,flags,kind,none,1#u64,0#u64,0#u64,0#u64,0#u64,0#u64,0#u16,0#u16,0#u8,false,0#u8,0#u8⟩
    ok (UScalar.cast .U32 out.secs.len,{ out with secs })
  function2 _ := ok false

def attached : List Nat × Nat := match (attach_eh_frame (σ := Unit) ⟨false,alloc.vec.Vec.new _,[],⟨[]⟩⟩ (frames .All false) true true () none).match with
  | .ok (_,out,eh) => (out.secs.val.map (·.size.val),eh.size.val)
  | _ => ([],0)
/-- The sizes of `.eh_frame` and `.eh_frame_hdr`. -/
def FrameAttachSizes := attached.1
/-- The size of the records afterwards. -/
def FrameAttachRecords := attached.2

end FrameRoomCases
