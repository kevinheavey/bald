import ElfReplaceOwn

/-! One name in a section, whose room is just enough, a name at the end of an old place, and two functions that are one byte too
close for two jumps. -/
open Aeneas Aeneas.Std Result bald_elf_replace_own
namespace StaysPutCases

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

end StaysPutCases
