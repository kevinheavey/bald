import MachoLayout

/-! Three sections of which the second needs 16 bytes of alignment and the last has only zeros. -/
open Aeneas Aeneas.Std Result
open bald_macho_layout
namespace MachoStackCases

def section_ (size : Std.U64) (align : Std.U32) (zeros : Bool) : bald_macho_core.OutSec :=
  ⟨"__DATA","__data",0#u32,align,⟨size,0#u64⟩,0#u64,0#u32,zeros,0#u32,0#u32,alloc.vec.Vec.new _⟩

/-- The addresses in the order of the sections, and the two ends. The last section goes first. -/
def stacked : Option (List Nat × Nat × Nat) :=
  match (stack (.from [section_ 5#u64 0#u32 false,section_ 3#u64 4#u32 false,section_ 7#u64 1#u32 true] (by simp; scalar_tac))
    (.from [0#u32,1#u32,2#u32] (by simp; scalar_tac)) 0x1001#u64).match with
  | .ok (.Ok (e,f),s) => some (s.val.map (·.addr.val),e.val,f.val)
  | _ => none

def StackBehind := stacked
def StackFilled := stacked

end MachoStackCases
