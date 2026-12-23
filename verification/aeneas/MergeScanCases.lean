import InputCacheMergeScan

/-! Plan and encode one or two small sections. -/
open Aeneas Aeneas.Std Result
open bald_input_cache_merge_scan
namespace MergeScanCases

def slice {T : Type} (w : List T) : Slice T := if h : w.length ≤ Usize.max then Slice.from w h else Slice.new _

/-- One fragment, two long lengths and an offset table of two words. -/
def part (order : Nat) (hashed2 : Bool) : bald_input_cache_format.MergeScanSec :=
  { shndx := (7#u32 : Std.U32), offsets := slice [0#u8,0#u8,0#u8,0#u8,1#u8,0#u8,0#u8,0#u8], long := slice (List.replicate 2 (Array.repeat 8#usize 3#u8)),
    order := slice (List.replicate order (Array.repeat 2#usize 5#u8)), frags := slice [Array.repeat 20#usize 9#u8], hashed2 }

def planned (secs : List bald_input_cache_format.MergeScanSec) : Option (Option Nat) :=
  match (MergeScanEncodePlan.new (slice secs)).match with
  | .ok p => some (p.map (·.encoded_len.val))
  | _ => none

def PlanLength := planned [part 1 true]
def PlanOrder := planned [part 2 true]

/-- Some bytes of the blob. -/
def stored (secs : List bald_input_cache_format.MergeScanSec) (size : Std.Usize) (spots : List Nat) : Option (List Nat) :=
  match (MergeScanEncodePlan.encode_into ⟨slice secs,1#u32,8#u32,size⟩ (slice (List.replicate size.val 0xa5#u8))).match with
  | .ok (some _,b) => some (spots.map fun i => (b.val.getD i 0#u8).val)
  | _ => none

/-- The top byte of the width tag needs the second hash of every section. -/
def BlobTag := stored [part 1 true,part 1 false] 128#usize [4,7]

/-- The numbers of fragments and long lengths, then the first long byte and the padding. -/
def OPT2 := stored [part 1 true] 68#usize [12,16,28,66]

/-- A buffer one byte longer than the plan. -/
def BlobLength : Option Bool :=
  match (MergeScanEncodePlan.encode_into ⟨slice [part 1 true],1#u32,8#u32,68#usize⟩ (slice (List.replicate 69 0#u8))).match with
  | .ok (r,_) => some r.isSome
  | _ => none

end MergeScanCases
