import LayoutBinSerial

/-! Inputs at the end of an output section that already has 5 bytes, and inputs
in a new order. -/
open Aeneas Aeneas.Std Result bald_layout_bin_serial
namespace SectionAppendCases

/-- Every name is at address 8, and no name is hinted. -/
instance : Foreign Unit := ⟨fun s => ok (8#usize,s.len),fun _ => ok none,fun _ => fail .undef⟩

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

/-- The row of a section 5 bytes into the second run of its file, which starts at offset 40 of section 7. -/
def PlacedRow : Option (Option Nat × Nat) :=
  let id (n : Std.U32) : bald_layout_merge_types.OutputSectionId := n
  let starts : List (bald_layout_merge_types.OutputSectionId × Std.U64) := [(id 3#u32,0#u64),(id 7#u32,40#u64)]
  match (runs.placed (Slice.from starts (by simp [starts]; scalar_tac)) 1#usize 5#u64).match with
  | .ok p => let t : Std.U32 := p.out_sec; some (some t.val,p.offset.val)
  | _ => none

/-- The slots of an unwind section, a dropped one and a section 5 bytes into the first run, as words. -/
def PlacedClass : Option (List (Nat × Nat × Nat)) :=
  let id (n : Std.U32) : bald_layout_merge_types.OutputSectionId := n
  let starts : List (bald_layout_merge_types.OutputSectionId × Std.U64) := [(id 7#u32,40#u64)]
  let place c :=
    runs.place_class ⟨⟨⟨fun _ _ => fail .undef⟩,fun _ _ => fail .undef⟩,fun _ _ => fail .undef⟩ c
      (Slice.from starts (by simp [starts]; scalar_tac)) ()
  match (do
    let a ← place ⟨2#u32,0#u32,0#u32⟩
    let b ← place ⟨0#u32,0#u32,0#u32⟩
    let c ← place ⟨5#u32,5#u32,0#u32⟩
    ok [a,b,c]).match with
  | .ok new => some (new.map fun c => (c.code.val,c.low.val,c.high.val))
  | _ => none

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

/-- Whether a section with an ordinary input takes a thread-local one. -/
def StoreKind : Option Bool :=
  match (store {output 1#u32 4#u64 5#u64 with inputs := 1#u8} ⟨1026#u64,1#u32,0#u64,4#u64,3#u64⟩ 62#u16 false false).match with
  | .ok (.Ok _,_) => some true
  | .ok (.Err _,_) => some false
  | _ => none

/-- Whether a section with an ordinary input takes another one. -/
def StoreEnds : Option Bool :=
  match (store {output 1#u32 4#u64 5#u64 with inputs := 1#u8} ⟨2#u64,1#u32,0#u64,4#u64,3#u64⟩ 62#u16 false false).match with
  | .ok (.Ok _,_) => some true
  | .ok (.Err _,_) => some false
  | _ => none

/-- LLD mode: the type of a section after an input without contents and one with contents. -/
def LldType : Option (List Nat) :=
  let word := (Array.make 1#usize [9#u8]).to_slice
  match (do
    let (_,out) ← (⟨false,alloc.vec.Vec.new _,[],⟨[]⟩⟩ : bald_layout_script_types.OutSecs).get_sec_for word 3#u64 8#u32 true
    out.get_sec_for word 3#u64 1#u32 true).match with
  | .ok (_,out) => some (out.secs.val.map (·.sh_type.val))
  | _ => none

/-- The flags of a section after a run with writable and merge flags. -/
def RunFlags : Option Nat :=
  match (runs.store_run (output 1#u32 4#u64 5#u64) ⟨2#u64,19#u64,1#u32,4#u64,3#u64⟩).match with
  | .ok (_,new) => some new.flags.val
  | _ => none

/-- LLD mode: a run without contents and one with contents, through the table of recent names. -/
def RunType : Option (List Nat) :=
  let word := (Array.make 1#usize [9#u8]).to_slice
  match (do
    let recent ← runs.Recent.new
    let hinted ← bald_layout_bin_hinted.HintedSections.new
    let (_,hinted,recent,out) ← runs.lld_section (hinted,recent) ⟨false,alloc.vec.Vec.new _,[],⟨[]⟩⟩ word 3#u64 8#u32
    runs.lld_section (hinted,recent) out word 3#u64 1#u32).match with
  | .ok (_,_,_,out) => some (out.secs.val.map (·.sh_type.val))
  | _ => none

/-- GNU mode: a run with contents and one without, through the table of recent names. -/
def RunClass : Option (List Nat) :=
  let word := (Array.make 1#usize [9#u8]).to_slice
  match (do
    let recent ← runs.Recent.new
    let (i,recent,out) ← runs.gnu_section recent ⟨false,alloc.vec.Vec.new _,[],⟨[]⟩⟩ word 2#u64 1#u32
    let (j,_,_) ← runs.gnu_section recent out word 2#u64 8#u32
    ok [i,j]).match with
  | .ok a => some (a.map UScalar.val)
  | _ => none

/-- The rows of a file after the binner noted where its second section went. -/
def WrittenRow : Option (List (Nat × Nat)) :=
  let none_ : bald_layout_placement.Placement := ⟨0#u32,0#u64⟩
  match (write_row (Array.make 3#usize [none_,none_,none_]).to_slice 1#usize 7#u32 45#u64).match with
  | .ok rows => some (rows.val.map fun p => (p.out_sec.val,p.offset.val))
  | _ => none

end SectionAppendCases
