import PltUnwind

/-! Observations of the record for a PLT of two entries. -/
open Aeneas Aeneas.Std Result bald_plt_unwind bald_plt_unwind_types
namespace PltRecordCases

def blank : Plan := .mk none 48#u64 1#u32 32#u64 0#u64 (Array.repeat 128#usize 0#u8) 0#u8 false true false 0#u64 0#u8 16#u8 0#u8 none

private theorem short (p : Plan) : (p.bytes.val.take p.len.val).length ≤ Std.Usize.max := by
  have := p.bytes.property
  have := Std.Usize.max_def
  rw [List.length_take]; scalar_tac

/-- The record for code at 0x1000 in a section at 0x2000, with a header of its own unless `cie` has one. -/
def made (cie : Option Std.U64) (split header ibt : Bool) : List Nat :=
  match (do
    let (r,p) ← x86.describe blank cie ⟨split,header,ibt,false⟩
    let .Ok _ := r | fail .panic
    let bytes : Slice Std.U8 := .from (p.bytes.val.take p.len.val) (short p)
    x86.relocate bytes p 0x2030#u64 0x1000#u64).match with
  | .ok (.Ok _,out) => out.val.map (·.val)
  | _ => []

def part (l : List Nat) (from_ n : Nat) := (l.drop from_).take n
/-- The distance to the header, and to the code. -/
def PltRecordBack := part (made (some 0#u64) false true false) 4 8
/-- Where the push of a lazy entry ends. -/
def PltRecordPush := part (made (some 0#u64) false true false) 23 9

/-- The place in the file, the address of the PLT and that of the frame description behind its own header. -/
def PltRecordRow : List Nat :=
  match (do
    let (r,p) ← x86.describe blank none ⟨false,true,false,false⟩
    let .Ok _ := r | fail .panic
    x86.place p 0x10#u64 0x500#u64 0x2000#u64 0x1000#u64).match with
  | .ok (.Ok r) => [r.at.val,r.row.1.val,r.row.2.val]
  | _ => []

end PltRecordCases
