import PePlacements

/-! Observations of moving what is in an output section. -/
open Aeneas Aeneas.Std Result bald_pe_placements
namespace PlacementCases

def at_ (out : Std.U32) (off : Std.U64) : bald_pe_write_plan.Placement := ⟨0#u32,out,off,.Retained,false,false⟩

def given (l : List bald_pe_write_plan.Placement) (h : l.length ≤ Std.Usize.max) : Placements := ⟨⟨alloc.vec.Vec.new _,0#usize⟩,⟨.from l h⟩,alloc.vec.Vec.new _⟩

/-- One before byte 4, one there and one in another section. -/
def MoveUp := match (Placements.shift (given [at_ 1#u32 3#u64,at_ 1#u32 4#u64,at_ 0#u32 4#u64] (by simp; scalar_tac)) 1#u32 4#u64 8#u64).match with
  | .ok (some _,p) => some (p.stored.val.map fun (x : bald_pe_write_plan.Placement) => x.off.val)
  | _ => none

/-- Section 1 stays, and section 2 goes to offset 8 of section 0. -/
def MoveOver := match (Placements.join (given [at_ 1#u32 3#u64,at_ 2#u32 1#u64] (by simp; scalar_tac)) 2#u32 0#u32 8#u64).match with
  | .ok (some _,p) => some (p.stored.val.map fun (x : bald_pe_write_plan.Placement) => (x.out.val,x.off.val))
  | _ => none

/-- Section 1 goes to offset 9 of section 0. -/
def MoveSend := match (Placements.send (given [at_ 0#u32 4#u64,at_ 1#u32 1#u64] (by simp; scalar_tac)) (.from [(0#u32,0#u64),(0#u32,9#u64)] (by simp; scalar_tac))).match with
  | .ok (some _,p) => some (p.stored.val.map fun (x : bald_pe_write_plan.Placement) => (x.out.val,x.off.val))
  | _ => none

/-- Section 2 went into 1, and that into 0. -/
def MoveChain := match (destination (.from [none,some (0#u32,8#u64),some (1#u32,5#u64)] (by simp; scalar_tac)) 2#u32).match with
  | .ok (o,by_) => some (o.val,by_.val)
  | _ => none

/-- All goes up by 10 bytes from 4 on, and by 20 from 6 on. -/
def MoveBreak := match (Placements.spread (given [at_ 1#u32 3#u64,at_ 1#u32 4#u64,at_ 1#u32 7#u64] (by simp; scalar_tac)) 1#u32 (.from [(4#u64,10#u64),(6#u64,20#u64)] (by simp; scalar_tac))).match with
  | .ok (some _,p) => some (p.stored.val.map fun (x : bald_pe_write_plan.Placement) => x.off.val)
  | _ => none
def MoveBreaks := MoveBreak

/-- Sections 64 and 66 are at byte 4, and all but 66 go up by 10. -/
def StayOnly := match (Placements.shift_but (⟨⟨⟨fun _ i => ok (decide (i.val = 66))⟩,fun f i => ok (decide (i.val = 66),f)⟩,fun _ i => ok (decide (i.val = 66))⟩ : core.ops.function.Fn Unit Std.Usize Bool)
    ⟨⟨⟨.from [(0#u64,0#u32),(5#u64,0#u32)] (by simp; scalar_tac)⟩,128#usize⟩,⟨.from [at_ 1#u32 4#u64,at_ 1#u32 4#u64] (by simp; scalar_tac)⟩,alloc.vec.Vec.new _⟩ 1#u32 4#u64 10#u64 ()).match with
  | .ok (some _,p) => some (p.stored.val.map fun (x : bald_pe_write_plan.Placement) => x.off.val)
  | _ => none
def StayNumber := StayOnly

/-- What is at byte 4 of section 1 goes to byte 40 of section 2. -/
def MoveOwn :=
  let place (o : Std.U64) : Option Std.U64 := if o.val = 4 then some 40#u64 else none
  match (Placements.relocate (⟨⟨⟨fun _ i => ok (place i)⟩,fun f i => ok (place i,f)⟩,fun _ i => ok (place i)⟩ : core.ops.function.Fn Unit Std.U64 (Option Std.U64))
    (given [at_ 1#u32 4#u64,at_ 1#u32 3#u64] (by simp; scalar_tac)) 1#u32 2#u32 ()).match with
  | .ok p => some (p.stored.val.map fun (x : bald_pe_write_plan.Placement) => (x.out.val,x.off.val))
  | _ => none

/-- The place of section 70, whose block has the bits 1, 5 and 6 behind two others. -/
def SlotRank := match (Slots.get ⟨⟨.from [(3#u64,0#u32),(98#u64,2#u32)] (by simp; scalar_tac)⟩,128#usize⟩ 70#usize).match with
  | .ok s => some (s.map fun (i : Std.Usize) => i.val)
  | _ => none

/-- Blocks with two sections, one and none. -/
def SlotCount := match (Slots.count ⟨⟨.from [(3#u64,9#u32),(1#u64,9#u32),(0#u64,9#u32)] (by simp; scalar_tac)⟩,192#usize⟩).match with
  | .ok s => some (s.blocks.val.map fun (b : Std.U64 × Std.U32) => b.2.val)
  | _ => none

/-- One object whose section 1 is at byte 4 of section 1 before. At the end it has to be at byte 7 of section 3. -/
def writers : Writers :=
  .from [⟨⟨⟨.from [(2#u64,0#u32)] (by simp; scalar_tac)⟩,2#usize⟩,(.from [at_ 1#u32 4#u64] (by simp; scalar_tac),fun j x => decide (j.val = 0 ∧ x.out.val = 3 ∧ x.off.val = 7))⟩] (by simp; scalar_tac)

def WriteOut := match (writers.place ⟨0#u32,1#u32⟩ 3#u32 7#u64).match with
  | .ok _ => true
  | _ => false

def WriteWhole := match (writers.write ⟨0#u32,1#u32⟩ (at_ 3#u32 7#u64)).match with
  | .ok _ => true
  | _ => false

end PlacementCases
