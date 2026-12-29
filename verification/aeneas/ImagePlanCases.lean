import PeWritePlan

/-! Observations of automatic image bases, of the section at an address and of what goes to the end of one. -/
open Aeneas Aeneas.Std Result bald_pe_write_plan
namespace ImagePlanCases

def dll : Slice Std.U8 := (Array.make 5#usize [97#u8,46#u8,100#u8,108#u8,108#u8]).to_slice

def value (r : Result Std.U64) : Option Nat := match r.match with | .ok x => some x.val | _ => none

/-- The base of a.dll in a 32-bit image, from a start near the end of memory. -/
def BaseHash := value (image_base.auto_image_base dll true (some 4294963200#u64))
/-- The last slot of either width. -/
def BaseSlot := value (image_base.base_from_hash 4095#u64 true (some 0#u64))
def BaseWide := value (image_base.base_from_hash 131071#u64 false (some 0#u64))

def sec (numbered : Bool) (rva size : Std.U64) : OutSec :=
  ⟨if numbered then some ⟨⟨1#u16,by decide⟩⟩ else none,alloc.vec.Vec.new _,0#u32,1#u64,size,rva,0#u64,false,none⟩

def look (l : List OutSec) (short : l.length ≤ Std.Usize.max) (rva : Std.U64) : Option (Option Nat) :=
  match (section_at_rva (.from l short) rva).match with
  | .ok r => some (r.map fun (id : Std.U32) => id.val)
  | _ => none

/-- An address just past a section. -/
def PE7 := look [sec true 16#u64 16#u64] (by simp; scalar_tac) 32#u64
/-- A range without a number starts first. -/
def SectionNumber := look [sec false 0#u64 64#u64,sec true 16#u64 16#u64] (by simp; scalar_tac) 20#u64
/-- The second of two sections that hold the address starts first. -/
def SectionOrder := look [sec true 16#u64 16#u64,sec true 8#u64 32#u64] (by simp; scalar_tac) 20#u64

/-- 5 bytes, of which 3 are in the file. -/
def output : OutSec :=
  { number := none, «name» := alloc.vec.Vec.new _, chars := 0#u32, align := 4#u64, size := 5#u64, rva := 0#u64, file_off := 0#u64, has_raw := true, initialized_size := some 3#u64 }

def seen (r : Result (Option Std.U64 × OutSec)) : Option (Option Nat × Nat × Nat × Option Nat) :=
  match r.match with
  | .ok (p,os) => some (p.map (·.val),os.size.val,os.align.val,os.initialized_size.map (·.val))
  | _ => none

def AppendRoom := seen (OutSec.append output 16#u64 2#u64)
/-- Everything from byte 5 on goes up by a multiple of 8. -/
def InsertRoom := match (OutSec.insert {output with size := 20#u64} 5#u64 8#u64 7#u64).match with
  | .ok (p,os) => some (p.map fun (x : Std.U64 × Std.U64) => (x.1.val,x.2.val),os.size.val,os.align.val)
  | _ => none
def AppendSection := seen (OutSec.append_section output {output with align := 8#u64, size := 6#u64, initialized_size := some 1#u64})

end ImagePlanCases
