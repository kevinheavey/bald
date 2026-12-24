import LayoutUnwind

/-! Observations of the size of a search table for three functions: narrow, with wide distances, and without rows. -/
open Aeneas Aeneas.Std Result bald_layout_unwind bald_eh_frame_policy
namespace FrameRoomCases

def frames (table : Table) (wide : Bool) : bald_layout_script_types.EhFrames :=
  ⟨1#u32,3#u8,alloc.vec.Vec.new _,96#u64,3#usize,0#u64,alloc.vec.Vec.new _,wide,table,none,none,.Gnu,false,false⟩

def size (table : Table) (wide : Bool) : Nat := match (table_size (frames table wide)).match with
  | .ok n => n.val
  | _ => 0

def FrameRoomRows := [size .All false,size .Unique true,size .Omit false]

end FrameRoomCases
