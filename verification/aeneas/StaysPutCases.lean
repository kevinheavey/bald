import ElfReplaceOwn

/-! One name in a section, whose room is just enough, a name at the end of an old place, and two functions that are one byte too
close for two jumps. -/
open Aeneas Aeneas.Std Result bald_elf_replace_own
namespace StaysPutCases

instance : Foreign Unit := by constructor <;> exact Unit
/-- The priority that nothing tells is 7. -/
instance : Calls Unit := by constructor <;> intros <;> first | exact ok 7#u64 | exact fail .undef

def StayRoom : Option Bool :=
  let pin : bald_elf_replace_copies.entry.Pinned := ⟨100#u64,30#u64,false,0#u64,false,none,false⟩
  let c : bald_elf_replace_elf.Section := ⟨0#u32,1#u32,0#u64,0#u64,0#u64,32#u64,0#u32,0#u32,1#u64,0#u64⟩
  let never : core.ops.function.Fn Unit (Std.U64 × Std.U64) Bool := ⟨⟨⟨fun _ _ => ok false⟩,fun _ _ => ok (false,())⟩,fun _ _ => ok false⟩
  match (stays.closure_1.Insts.CoreOpsFunctionFnTupleShared6PairU64PinnedBool.call never (96#u64,c) (4#u64,pin)).match with
  | .ok b => some b
  | _ => none

def PlainEnd : Option Bool :=
  let empty : core.iter.traits.iterator.Iterator Unit Std.U64 := { next := fun _ => ok (none,()) }
  match (places.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared3U64Bool.call_once empty (10#u64,4#u64) 14#u64).match with
  | .ok b => some b
  | _ => none

def NearJump : Option Bool :=
  let pin : bald_elf_replace_copies.entry.Pinned := ⟨96#u64,30#u64,true,0#u64,false,none,false⟩
  let any : core.ops.function.Fn Unit (Std.U64 × bald_elf_replace_copies.entry.Pinned) Bool :=
    ⟨⟨⟨fun _ _ => ok true⟩,fun _ _ => ok (true,())⟩,fun _ _ => ok true⟩
  match (jumps.closure.Insts.CoreOpsFunctionFnTupleShared5PairU64PinnedBool.call any (100#u64,5#u64,4#u64) (0#u64,pin)).match with
  | .ok b => some b
  | _ => none

/-- The kinds for a section with these flags, one named `.data.rel.ro` or one that only starts so far. -/
private def asked (kind : Std.U32) (flags : Std.U64) (zeroed : Bool) (size : Std.Usize) (guarded : Bool := false) : Option (List Nat) :=
  let c : bald_elf_replace_elf.Section := ⟨0#u32,kind,flags,0#u64,0#u64,32#u64,0#u32,0#u32,1#u64,0#u64⟩
  let whole : List Std.U8 := [46#u8,100#u8,97#u8,116#u8,97#u8,46#u8,114#u8,101#u8,108#u8,46#u8,114#u8,111#u8]
  match (kinds c (.from (whole.take size.val) (by simp [whole]; scalar_tac)) zeroed guarded).match with
  | .ok r => some (r.val.map (·.val))
  | _ => none

def KindZeroed := asked 1#u32 3#u64 true 5#usize
def KindLoaded := asked 8#u32 1027#u64 true 5#usize
def KindRelro := [asked 1#u32 3#u64 false 12#usize,asked 1#u32 3#u64 false 5#usize]
/-- The image has protected room. -/
def KindGuarded := asked 1#u32 3#u64 false 12#usize true

/-- A section that is both written and run is refused. -/
def PlaceBoth : Option Bool :=
  let c : bald_elf_replace_elf.Section := ⟨0#u32,1#u32,7#u64,0#u64,0#u64,32#u64,0#u32,0#u32,1#u64,0#u64⟩
  match (placeable c (.from [] (by simp)) false false).match with
  | .ok (.Ok zeroed) => some zeroed
  | _ => none

/-- A section of 8 bytes, and the old place of 8 bytes at 96 in an array from 64 to 128. -/
def SlotSize : Option (List (Nat × Nat)) :=
  let c : bald_elf_replace_elf.Section := ⟨0#u32,14#u32,0#u64,0#u64,0#u64,8#u64,0#u32,0#u32,8#u64,0#u64⟩
  match (in_turn (.from [(0#u64,96#u64,8#u64)] (by simp; scalar_tac)) (.from [(0#u64,0#usize)] (by simp; scalar_tac)) (.from [c] (by simp; scalar_tac))
    (64#u64,128#u64) (.new _)).match with
  | .ok (_,slots) => some (slots.val.map fun s => (s.1.val,s.2.val))
  | _ => none

end StaysPutCases
