import LayoutBinHosted
/-! Observations of the inputs that wait. -/
open Aeneas Aeneas.Std Result bald_layout_bin_hosted
namespace HostedCases

inductive World : Type
local instance : Foreign World := by constructor
def got : Slice Std.U8 := Array.to_slice (Array.make 4#usize [46#u8,103#u8,111#u8,116#u8])
def bss : Slice Std.U8 := Array.to_slice (Array.make 4#usize [46#u8,98#u8,115#u8,115#u8])
def made : Slice (Slice Std.U8 × Std.U64) := .from [(got,3#u64)] (by simp; scalar_tac)
instance : Calls World := by
  constructor
  exact ok made

def sec (n : Slice Std.U8) (size align : Std.U64) : bald_layout_merge_types.OutputSection := ⟨n,3#u64,1#u32,none,align,size,0#u64,0#u64,0#u64,0#u64,0#u16,0#u16,0#u8,true,0#u8,0#u8⟩
/-- `.got` with 8 bytes of inputs and `.bss` with 12, which GNU ld puts behind the linker's own. -/
def given : bald_layout_script_types.OutSecs := ⟨false,.from [sec got 8#u64 0#u64,sec bss 12#u64 4#u64] (by simp; scalar_tac),[(got,0#u32),(bss,1#u32)],⟨[]⟩⟩

def run : Option (List (Nat × Nat) × List Nat) :=
  match (set_aside given true false).match with
  | .ok (h,out) => some (h.val.map fun x => (x.size.val,x.align.val),out.secs.val.map (·.size.val))
  | _ => none

/-- The sizes that are left for the linker's own bytes. -/
def HostedSize : Option (List Nat) := run.map (·.2)
/-- What waits: the sizes of the inputs, and the alignments. -/
def HostedAlign : Option (List (Nat × Nat)) := run.map (·.1)
end HostedCases
