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

/-- GNU mode: an input with contents, then two without. The class keeps them apart. -/
private def gnu : Option (List Nat) :=
  let other := (Array.make 1#usize [9#u8]).to_slice
  match (do
    let (i,out) ← (⟨false,alloc.vec.Vec.new _,[],⟨[]⟩⟩ : bald_layout_script_types.OutSecs).get_or_add true other 2#u64 1#u32
    let (j,out) ← out.get_or_add true other 2#u64 8#u32
    let (k,_) ← out.get_or_add true other 2#u64 8#u32
    ok [i,j,k]).match with
  | .ok a => some (a.map UScalar.val)
  | _ => none

def GnuOrphan : Option (List Nat) := gnu
def GnuStatement : Option (List Nat) := gnu
def GnuEmpty : Option (List Nat) := gnu

/-- The flags of a section after a writable input. -/
def StoreFlags : Option Nat :=
  match (store (output 1#u32 4#u64 5#u64) ⟨1#u64,1#u32,0#u64,4#u64,3#u64⟩ 62#u16 false false).match with
  | .ok (_,new) => some new.flags.val
  | _ => none

/-- LLD mode: the type of a section after an input without contents and one with contents. -/
def LldType : Option (List Nat) :=
  let word := (Array.make 1#usize [9#u8]).to_slice
  match (do
    let (_,out) ← (⟨false,alloc.vec.Vec.new _,[],⟨[]⟩⟩ : bald_layout_script_types.OutSecs).get_sec_for word 3#u64 8#u32 true
    out.get_sec_for word 3#u64 1#u32 true).match with
  | .ok (_,out) => some (out.secs.val.map (·.sh_type.val))
  | _ => none

end SectionAppendCases
