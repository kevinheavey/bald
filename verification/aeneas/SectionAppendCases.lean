import LayoutBinSerial

/-! Inputs at the end of an output section that already has 5 bytes, and inputs
in a new order. -/
open Aeneas Aeneas.Std Result bald_layout_bin_serial
namespace SectionAppendCases

def output (kind : Std.U32) (align size : Std.U64) : bald_layout_merge_types.OutputSection :=
  { «name» := Slice.new Std.U8, flags := 2#u64, sh_type := kind, script_command := none, align, size
    entsize := 0#u64, addr := 0#u64, lma := 0#u64, offset := 0#u64, rank := 0#u16, mbind_node := 0#u16
    inputs := 0#u8, script_name_primary := false, backend_metadata := 0#u8, script_input_policy := 0#u8 }

/-- The offset, then the size, alignment and type of the output section. -/
def after (old : bald_layout_merge_types.OutputSection) (kind : Std.U32) (align room : Std.U64) :
    Option (Option Nat × Nat × Nat × Nat) :=
  match (append old kind align room).match with
  | .ok (r,new) => some ((match r with | .Ok o => some o.val | .Err _ => none),new.size.val,new.align.val,new.sh_type.val)
  | _ => none

def AppendAlign := after (output 1#u32 4#u64 5#u64) 1#u32 8#u64 3#u64
def AppendKind := after (output 8#u32 4#u64 5#u64) 1#u32 4#u64 3#u64
def AppendSize := after (output 1#u32 4#u64 5#u64) 1#u32 4#u64 18446744073709551615#u64

/-- The offsets of four inputs, then the size of their output section. -/
def assigned : Option (List Nat × Nat) :=
  let inputs : List (Std.U64 × Std.U64) := [(3#u64,1#u64),(0#u64,8#u64),(5#u64,4#u64),(1#u64,1#u64)]
  match (bald_arithmetic.offsets.assign (Slice.from inputs (by simp [inputs]; scalar_tac))).match with
  | .ok (.Ok size,new) => some (new.val.map (·.1.val),size.val)
  | _ => none

def AssignSize := assigned
def AssignOffset := assigned

end SectionAppendCases
