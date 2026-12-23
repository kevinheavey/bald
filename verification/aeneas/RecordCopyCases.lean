import OutputRecordCopy

/-! Copy short records, queue the pieces that changed, and bound the ranges that a writer keeps. -/
open Aeneas Aeneas.Std Result
open bald_output_record_copy coverage
namespace RecordCopyCases

def octets (w : List Std.U8) : Slice Std.U8 := if h : w.length ≤ Usize.max then Slice.from w h else Slice.new _

def record (old new : List Std.U8) : RecordCopy := ⟨octets old,octets new⟩

def copied (old new : List Std.U8) : Option (List Nat) :=
  match (RecordCopy.copy_changed 2#usize (record old new)).match with
  | .ok p => some (p.bytes.val.map (·.val))
  | _ => none

def CopyChunk := copied [1#u8,2#u8,3#u8,4#u8] [1#u8,2#u8,5#u8,4#u8]
def CopyTail := copied [1#u8,2#u8,3#u8] [1#u8,2#u8,5#u8]

/-- The bytes that a run gets and the bytes left behind it. -/
def TakeRun : Option (Option Nat × Nat) :=
  match (RecordCopy.take (octets [1#u8,2#u8,3#u8]) (octets [7#u8,8#u8])).match with
  | .ok (p,rest,_) => some (p.map (·.bytes.val.length),rest.val.length)
  | _ => none

def pending (old new : List Std.U8) : Option Bool :=
  match (record old new).is_pending.match with
  | .ok b => some b
  | _ => none

def PendingRun := (pending [1#u8] [1#u8],pending [1#u8] [2#u8])

def SerialBatch : List (Option Bool) :=
  [(false,4096#usize),(false,4097#usize),(true,4097#usize)].map fun (one,bytes) =>
    match (is_serial one bytes).match with
    | .ok b => some b
    | _ => none

/-- Eight file bytes at offset 100. -/
def section_ : bald_layout_merge_types.OutputSection :=
  ⟨octets [],0#u64,1#u32,none,1#u64,8#u64,0#u64,0#u64,(0#u64 : Std.U64),(100#u64 : Std.U64),0#u16,0#u16,(0#u8 : Std.U8),false,
    (0#u8 : Std.U8),(0#u8 : Std.U8)⟩

def KeptPrefix : List (Option Bool) := [108#u64,107#u64].map fun file =>
  match (FileBackedSection.prefix section_ 1#u64 8#usize file).match with
  | .ok (.Ok _) => some true
  | .ok (.Err _) => some false
  | _ => none

def KeptUnwind : List (Option Bool) := [4#u64,5#u64].map fun size =>
  match (FileBackedSection.unwind section_ 4#u64 size 200#u64).match with
  | .ok (.Ok _) => some true
  | .ok (.Err _) => some false
  | _ => none

/-- Which of three pieces stay when a piece is pending if it is not zero. -/
def QueueOrder : Option (Option (List Nat)) :=
  let pieces : Slice (Option Std.U8) := if h : [some 1#u8,some 0#u8,some 2#u8].length ≤ Usize.max then Slice.from _ h else Slice.new _
  let pending : core.ops.function.Fn Unit Std.U8 Bool := { call := fun _ p => ok (p.val != 0), FnMutInst := ⟨⟨fun _ p => ok (p.val != 0)⟩,fun u p => ok (p.val != 0,u)⟩ }
  match (queue (core.iter.traits.iterator.IteratorSliceIter (Option Std.U8)) pending ⟨pieces,0⟩ 3#usize ()).match with
  | .ok r => some (r.map (·.val.map (·.val)))
  | _ => none

end RecordCopyCases
