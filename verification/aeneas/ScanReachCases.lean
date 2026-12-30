import ResolveScanOrder

/-! Two archives in one group between an object and a later archive. -/
open Aeneas Aeneas.Std Result bald_resolve_scan_order
namespace ScanReachCases

def words (l : List Std.U32) (h : l.length ≤ Usize.max := by scalar_tac) : alloc.vec.Vec Std.U32 := alloc.vec.Vec.from l h

/-- Inputs 1 and 2 are members of one archive, 3 of another in the same
group, and 4 is a later input. -/
def order : ScanOrder :=
  ⟨words [2#u32,4#u32,4#u32,4#u32,10#u32],none,alloc.vec.Vec.from [] (by scalar_tac),
    words [0#u32,1#u32,1#u32,3#u32,4#u32],false,false,false,false⟩

def shown (r : Result (Std.U8 × Std.Usize)) : Option (Nat × Nat) :=
  match r.match with
  | .ok (c,i) => some (c.val,i.val)
  | _ => none

def keys (r : Std.Usize) : List (Option (Nat × Nat)) :=
  [0#usize,1#usize,2#usize,3#usize,4#usize].map fun i => shown (order.key i r)

def ScanArchive := keys 2#usize
def ScanGroup := keys 3#usize
def ScanLater := keys 0#usize
def ScanPassed := match (order.backward 0#usize 4#usize).match, (order.backward 2#usize 3#usize).match with
  | .ok a,.ok b => some (a,b)
  | _,_ => none
def ScanBlocks := match (order.blocks 0#usize 4#usize).match with
  | .ok a => some a
  | _ => none

/-- Which inputs stand in a group with an archive. -/
def ScanGroups : List (Option Bool) := [0#usize,1#usize,2#usize,3#usize,4#usize].map fun i => match (order.grouped i).match with
  | .ok b => some b
  | _ => none

/-- Two members of `a` and one of `b` in one group, an object, and then `a` twice, each in its own unit. -/
def ScanFirsts : Option (List Nat) :=
  let names : List (Option Str) := [some (toStr "a"),some (toStr "a"),some (toStr "b"),none,some (toStr "a"),some (toStr "a")]
  let archive : core.ops.function.Fn Unit Std.Usize (Option Str) :=
    ⟨⟨⟨fun _ i => ok (names[i.val]?.join)⟩,fun f i => ok (names[i.val]?.join,f)⟩,fun _ i => ok (names[i.val]?.join)⟩
  match (archive_starts archive (Slice.from [2#u32,2#u32,2#u32,4#u32,6#u32,8#u32] (by scalar_tac)) ()).match with
  | .ok v => some (v.val.map (·.val))
  | _ => none

end ScanReachCases
