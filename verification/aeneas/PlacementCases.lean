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

/-- All goes up by 10 bytes from 4 on, and by 20 from 6 on. -/
def MoveBreak := match (Placements.spread (given [at_ 1#u32 3#u64,at_ 1#u32 4#u64,at_ 1#u32 7#u64] (by simp; scalar_tac)) 1#u32 (.from [(4#u64,10#u64),(6#u64,20#u64)] (by simp; scalar_tac))).match with
  | .ok (some _,p) => some (p.stored.val.map fun (x : bald_pe_write_plan.Placement) => x.off.val)
  | _ => none
def MoveBreaks := MoveBreak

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

/-- The first items of an iterator, four at most. -/
def first {I T : Type} (it : core.iter.traits.iterator.Iterator I T) : Nat → I → Result (List T)
  | 0, _ => ok []
  | n+1, i => do
    let (x,i) ← it.next i
    match x with
    | none => ok []
    | some x =>
      let rest ← first it n i
      ok (x :: rest)

/-- Sections 1, 3 and 65 have a place, and the image leaves out the second of them. -/
def kept : Option (List (Nat × Nat)) :=
  let p : Placements := {given [at_ 1#u32 5#u64,{at_ 1#u32 6#u64 with disposition := .Discarded},at_ 1#u32 7#u64] (by simp; scalar_tac) with
    slots := ⟨.from [(10#u64,0#u32),(2#u64,2#u32)] (by simp; scalar_tac),66#usize⟩}
  match (do first (core.iter.traits.iterator.IteratorFilter (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair
      (core.iter.traits.iterator.IteratorFlatMap (core.iter.traits.iterator.IteratorEnumerate (core.iter.traits.iterator.IteratorSliceIter (Std.U64 × Std.U32)))
        (core.iter.traits.collect.IntoIterator.Blanket (core.iter.traits.iterator.IteratorMap
          (core.iter.sources.successors.Successors.Insts.CoreIterTraitsIteratorIterator Slots.sections.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared2U64OptionU64)
          Slots.sections.closure.closure_2.Insts.CoreOpsFunctionFnMutTupleU64Usize))
        Slots.sections.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared1PairU64U32MapSuccessorsU64closureclosure_2) (core.iter.traits.iterator.IteratorSliceIter bald_pe_write_plan.Placement))
      Placements.kept.closure.Insts.CoreOpsFunctionFnMutTupleShared2PairUsizeShared1PlacementBool) 4 (← p.kept)).match with
  | .ok l => some (l.map fun x => (x.1.val,x.2.off.val))
  | _ => none

def KeptOnly := kept
def KeptBlock := kept
def KeptBits := kept

end PlacementCases
