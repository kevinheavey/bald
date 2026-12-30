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
