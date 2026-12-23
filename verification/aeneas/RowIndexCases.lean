import InputCacheIndex

/-! Decode four rows with a skipped or invalid one, and index repeated paths. -/
open Aeneas Aeneas.Std Result
open bald_input_cache_index
namespace RowIndexCases

def slice {T : Type} (w : List T) : Slice T := if h : w.length ≤ Usize.max then Slice.from w h else Slice.new _

def decoder : core.ops.function.Fn (Nat → Decision Nat) Std.Usize (Decision Nat) :=
  let once : core.ops.function.FnOnce (Nat → Decision Nat) Std.Usize (Decision Nat) := { call_once := fun f i => ok (f i.val) }
  { FnMutInst := { FnOnceInst := once, call_mut := fun f i => ok (f i.val,f) }, call := fun f i => ok (f i.val) }

def hasher : core.ops.function.Fn Unit Nat Std.U64 :=
  let once : core.ops.function.FnOnce Unit Nat Std.U64 := { call_once := fun _ _ => ok 7#u64 }
  { FnMutInst := { FnOnceInst := once, call_mut := fun _ _ => ok (7#u64,()) }, call := fun _ _ => ok 7#u64 }

/-- Row 1 is left out. -/
def skipping (i : Nat) : Decision Nat := if i = 1 then .Skip else .Index i
/-- Row 1 is invalid. -/
def failing (i : Nat) : Decision Nat := if i = 1 then .Invalid else .Index i

def serial (f : Nat → Decision Nat) : Option (List (Option Nat) × List Nat × Bool) :=
  match (collect_rows decoder hasher 3#usize f ()).match with
  | .ok (e,h,v) => some (e.val,h.val.map (·.val),v)
  | _ => none

def RowInvalid := serial failing
def RowHash := (serial skipping).map (·.2.1)

/-- The second worker's two rows. -/
def RowWorker : Option (List (Option Nat)) :=
  match (fill_rows decoder hasher 2#usize (slice [none,none]) (slice [0#u64,0#u64]) skipping ()).match with
  | .ok (_,e,_) => some e.val
  | _ => none

/-- Three rows, where the first and the last have the same path. All hashes are the same. -/
def rows : Slice (Option (Slice Std.U8 × Nat)) := slice [some (slice [1#u8],10),some (slice [2#u8],20),some (slice [1#u8],30)]

/-- The kept places and the pairs. -/
def PUB4 : Option (List Nat × List (Nat × Nat)) := do
  let step := fun (t,r) at_ => match (index_row rows 0#u64 at_ t r).match with
    | .ok (some _,t,r) => some (t,r)
    | _ => none
  let (t,r) ← [0#usize,1#usize,2#usize].foldlM step ([],alloc.vec.Vec.new _)
  some (t.map (·.2.val),r.val.map fun p => (p.1.val,p.2.val))

def RowSame : Option Bool :=
  match (same_path rows 0#usize 2#usize).match with
  | .ok b => some b
  | _ => none

/-- The rows after the first gives way to the last, whose value grows by one. -/
def RowReplace : Option (List (Option Nat)) :=
  match (bald_input_cache_index.replace (slice [some 10,some 20,some 30]) 0#usize 2#usize).match with
  | .ok (r,back) => some (back (r.map (· + 1))).val
  | _ => none

end RowIndexCases
