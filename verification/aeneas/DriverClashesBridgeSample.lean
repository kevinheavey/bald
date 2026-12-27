import DriverClashesBridge

/-! A common index and call for both independently compiled adapters.
Positions (0,1) and (1,2) deliberately differ in both coordinates. -/
open Aeneas Aeneas.Std
namespace DriverClashesBridge.Sample

def files (a b : Std.U16) (left right : Std.U32) : View :=
  ⟨false,false,[⟨1,[left.val],[(0,0),(a.val,7)]⟩,
                ⟨2,[right.val],[(0,0),(0,0),(b.val,7)]⟩]⟩

def x : Slice Std.U8 := Slice.from [120#u8] (by scalar_tac)

def arg : Row (Slice Std.U8) :=
  ⟨x,0#u32,.section 0#u32 1#u32,3#u8,0#u8,0#u8,0#u8,.none,false,false,0#u8⟩

end DriverClashesBridge.Sample
