import DriverPassKeep
import ComdatWalkCases
import SymbolStepCases

/-! Follow the two translated walks on a weak definition and a later strong one. -/
namespace DriverPassKeep.Controls
open Aeneas Aeneas.Std Result SymbolStepCases
open bald_resolve_walk
open bald_resolve_comdat (file_mask)

private def sliceOf {α : Type} (xs : List α) (h : xs.length ≤ 100 := by simp) : Slice α :=
  Slice.from xs (by scalar_tac)

private def object (grouped : Bool) (member : Std.U32) :
    bald_resolve_comdat.bald_input_types.ObjectFile (σ := Unit) :=
  { ComdatWalkCases.file with
    sections := sliceOf [⟨0#u32,0#u32,0#u64,0#u64,0#u64,0#u64,0#u32,0#u32,0#u64,0#u64⟩,
      ⟨0#u32,1#u32,2#u64,0#u64,0#u64,1#u64,0#u32,0#u32,1#u64,0#u64⟩]
    comdat_groups := if grouped then sliceOf [⟨7#u64,sliceOf [member],3#u32,0#u8,true⟩] else sliceOf []
    comdat_order := if grouped then sliceOf [0#u32] else sliceOf []
    comdat_offsets := Std.Array.make 17#usize (0#u32 :: List.replicate 16 (if grouped then 1#u32 else 0#u32)) (by simp)
    comdat_bytes := if grouped then sliceOf [1#u32] else sliceOf [] }

private def pair (grouped : Bool) := sliceOf [object grouped 1#u32,object grouped 1#u32]

theorem plain : Ungrouped (pair false) := by
  have one : ∀ f ∈ (pair false).val, f = object false 1#u32 := by simp [pair,sliceOf]
  refine ⟨?_,fun f m => by rw [one f m]; rfl,?_⟩
  · change 2 ≤ Std.U32.max
    scalar_tac
  intro f m sh _
  rw [one f m]
  have zero (k : Nat) : bald_resolve_comdat.bound (object false 1#u32) k = 0 := by
    change ((List.replicate 17 (0#u32 : Std.U32)).getD k 0#u32).val = 0
    rw [List.getD_eq_getElem?_getD,List.getElem?_replicate]
    split <;> rfl
  exact ⟨by rw [zero,zero],by rw [zero]; exact Nat.zero_le _,by intro g mg; cases mg⟩

theorem repeated_group : ¬Ungrouped (pair true) := by
  intro h
  have empty := h.empty (object true 1#u32) (by simp [pair,sliceOf])
  cases empty

#print axioms plain
#print axioms repeated_group

private def regular (info : Std.U8) (flags : Std.U64) : bald_input_types.ObjectFile (σ := Unit) :=
  { file 0#u32 (symbol info) with
    origin := ⟨0#u32,0#u32,0#u32⟩
    sections := sliceOf [⟨0#u32,0#u32,0#u64,0#u64,0#u64,0#u64,0#u32,0#u32,0#u64,0#u64⟩,
      ⟨0#u32,1#u32,flags,0#u64,0#u64,1#u64,0#u32,0#u32,1#u64,0#u64⟩] }

private def on : Contents := ⟨fun _ => (0,1),fun _ _ => ⟨0#usize,0#u32,false⟩,fun _ => true⟩

private def result (groups : Bool) (member : Std.U32) (flags : Std.U64) :
    Option (Nat × Option (List Bool) × Nat × List Nat) := do
  let f := object groups member
  let (_,_,lost) ← got (bald_resolve_comdat.walk_shard (sliceOf [f,f]) direct 0#usize [] () (alloc.vec.Vec.new _))
  let rows := sliceOf (lost :: List.replicate 15 (alloc.vec.Vec.new _)) (by simp)
  let starts := sliceOf (List.replicate 16 0#usize)
  let (some (first,_),next) ← got (file_mask rows 0#u32 f.comdat_groups (Slice.len f.sections) starts true) | none
  let (some (second,_),_) ← got (file_mask rows 1#u32 f.comdat_groups (Slice.len f.sections) next false) | none
  let inputs : Inputs (σ := Unit) := ⟨sliceOf [regular 0x21#u8 2#u64,regular 0x11#u8 flags],
    sliceOf [first,second],⟨false,false⟩⟩
  let t := { table with excludes := fun _ _ => ok true }
  let (some g,_,_,[]) ← got (walk_shard t reports inputs none (sliceOf [])
    ⟨⟨alloc.vec.Vec.new _⟩,alloc.vec.Vec.new _,alloc.vec.Vec.new _,false⟩ []) | none
  let .Section src := g.def | none
  return (lost.val.length,second.map (·.val),(show Std.U32 from src.file).val,BindLeaves.omitted (exclusions inputs on))

-- Loss count, second mask, provider file, additional omissions.
#guard result false 1#u32 2#u64 == some (0,none,1,[])
#guard result true 1#u32 2#u64 == some (1,some [false,true],0,[])
#guard result false 1#u32 0x80000002#u64 == some (0,none,0,[LinkIndex.stride + 1])
-- A bad member in the losing file rejects the mask instead of keeping everything.
#guard result true 2#u32 2#u64 == none

end DriverPassKeep.Controls
