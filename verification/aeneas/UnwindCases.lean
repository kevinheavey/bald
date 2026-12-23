import PeIncrUnwinds

/-! Observations of the exception records of an old image. Its words are given by file offset. -/
open Aeneas Aeneas.Std Result bald_pe_incr_unwinds
namespace UnwindCases

instance : Foreign Unit := ⟨List (Nat × Std.U32),fun l x => ok ((l.find? (·.1 == x.val)).map (·.2))⟩

/-- Two functions with their unwind data at 0x40, which is byte 100 of the file. -/
def image (size : Nat) (data : Std.U32) : List (Nat × Std.U32) :=
  [(0,16#u32),(size-4,64#u32),(size,32#u32),(2*size-4,64#u32),(100,data)]

def records (arm64 : Bool) (used : Std.Usize) (words : List (Nat × Std.U32)) (start stop : Std.U64) : Option (List (Nat × Option Nat × Bool)) :=
  match (Records.within ⟨words,arm64,some (0#usize,used),.from [(64#u64,100#u64,4#u64)] (by simp; scalar_tac)⟩ start stop).match with
  | .ok (some v) => some (v.val.map fun r => (r.begin.val,r.data.map (·.val),r.alone))
  | _ => none

/-- The range starts at the second function. -/
def UnwindStart := records false 24#usize (image 12 0#u32) 32#u64 33#u64
/-- The range ends at the second function. -/
def UnwindStop := records false 24#usize (image 12 0#u32) 0#u64 32#u64
/-- Bit 20 of ARM64's unwind data means that a handler follows. -/
def UnwindHandler := records true 8#usize (image 8 1048576#u32) 0#u64 64#u64

end UnwindCases
