import PeIncrGaps

/-! Observations of cold gaps and of slots that are used again. -/
open Aeneas Aeneas.Std Result bald_pe_incr_gaps bald_pe_incr_model
namespace GapCases
instance : Foreign Unit := ⟨fun _ => ok (alloc.vec.Vec.new _)⟩

def gap (off capacity : Std.U64) : SectionState := ⟨alloc.vec.Vec.new _,0#u32,off,capacity,capacity⟩
def output : OutputState := ⟨alloc.vec.Vec.new _,0#u32,4096#u64,0#u64,4096#u64,0#u64,(0#u64,0#u64),0#u64⟩
def pin (rva : Std.U64) : Pinned := ⟨0#u128,rva,0#u64⟩

/-- A gap of 16 bytes at 0x1010, with a pin on its first byte, on its last and just past it. -/
def scanned : Option (List Bool) :=
  match ([4112#u64,4127#u64,4128#u64].mapM fun p =>
    FreeGap.eligible (gap 16#u64 16#u64) (Array.make 1#usize [pin p]).to_slice none (Array.make 1#usize [output]).to_slice).match with
  | .ok l => some l
  | _ => none
/-- The same with a sorted copy that also has a lower pin. -/
def indexed : Option (List Bool) :=
  match ([4112#u64,4127#u64,4128#u64].mapM fun p =>
    FreeGap.eligible (gap 16#u64 16#u64) (Array.make 1#usize [pin p]).to_slice (some (Array.make 2#usize [4096#u64,p]).to_slice)
      (Array.make 1#usize [output]).to_slice).match with
  | .ok l => some l
  | _ => none
def PinLinear := scanned
def PinFirst := indexed
def PinPast := indexed

def always : core.ops.function.FnOnce Unit Std.U64 Bool := ⟨fun _ _ => ok true⟩

/-- Reuse a slot of eight bytes at 0x1010 for six bytes. The symbol at offset two was at `old`. -/
def reused (raw old : Std.U64) (bss : Bool) : Option Bool :=
  match (reuse.Request.can_reuse always ⟨4096#u64,raw,6#u64,8#u64,bss,(Array.make 1#usize [(2#u64,old)]).to_slice⟩ (gap 16#u64 8#u64) ()).match with
  | .ok b => some b
  | _ => none
/-- The symbol stays, then it moves within the slot. -/
def ReusePin := [reused 64#u64 4114#u64 false,reused 64#u64 4116#u64 false]
/-- The bytes end with the file, then one past it, then one past it without bytes in the file. -/
def ReuseFile := [reused 22#u64 4114#u64 false,reused 21#u64 4114#u64 false,reused 21#u64 4114#u64 true]

def allowed : core.ops.function.Fn Unit (Std.U64 × Std.U64) Bool :=
  { FnMutInst := { FnOnceInst := ⟨fun _ _ => ok true⟩, call_mut := fun _ _ => ok (true,()) }, call := fun _ _ => ok true }
/-- Take `size` bytes, aligned to 16, from gaps in an output at 4096: the offset and the capacity of the place, the gaps afterwards, and how many
of them are new. -/
def placed (gaps : alloc.vec.Vec SectionState) (size : Std.U64) : Option (Option (Nat × Nat) × List (Nat × Nat) × Nat) :=
  match (Gaps.take_from ⟨alloc.vec.VecFreeGap.Insts.Bald_pe_incr_gapsGapQueue.take,alloc.vec.VecFreeGap.Insts.Bald_pe_incr_gapsGapQueue.put_back⟩
    allowed gaps (alloc.vec.Vec.new _) (0#u32,4096#u64) 16#u64 size ()).match with
  | .ok (r,left,split) => some (r.map fun (off,capacity,_) => (off.val,capacity.val),left.val.map fun g => (g.off.val,g.capacity.val),split.val.length)
  | _ => none
def one (off capacity : Std.U64) : alloc.vec.Vec SectionState := .from [gap off capacity] (by simp; scalar_tac)
/-- Eight bytes from offset 8 on are gone before the first aligned address. -/
def TakePad := placed (one 8#u64 16#u64) 12#u64
def TakeRest := placed (one 8#u64 40#u64) 16#u64
def TakeGrow := placed (one 0#u64 400#u64) 256#u64
def TakeSmall := placed (one 0#u64 400#u64) 256#u64
def TakeExact := placed (one 0#u64 32#u64) 32#u64

end GapCases
