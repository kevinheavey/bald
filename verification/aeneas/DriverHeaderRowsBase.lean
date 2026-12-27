import HeaderHandoverCases

/-! Inhabit the unrelated payload of the translated full layout. These
values are never used as the expected LOADs. The PC pass supplies all
segments and output sections independently. -/
open Aeneas Aeneas.Std
namespace DriverHeaderRows.Controls

set_option maxHeartbeats 3000000 in
def base : bald_output_header_layout.bald_layout_types.Layout (σ := Unit) := by
  repeat' first
    | exact ()
    | exact false
    | exact none
    | exact []
    | exact alloc.vec.Vec.new _
    | exact 0#u64
    | exact 0#u32
    | exact 0#u16
    | exact 0#u8
    | exact 0#usize
    | constructor!

#print axioms base
end DriverHeaderRows.Controls
