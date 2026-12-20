import Names
import Extent
import Memory

/-! Execute the extracted programs independently of the proofs. A failed
or diverging computation cannot stand in for a Rust-level refusal. -/
open Aeneas Aeneas.Std Result

private def sample : Slice Std.U8 :=
  .from [1#u8,42#u8] (by simp; scalar_tac)

-- The tenth digit contributes 2^64, which cannot be retained in u64.
def X83 : Option (Bool × Nat) :=
  let tooLong : Slice Std.U8 :=
    .from (List.replicate 9 128#u8 ++ [2#u8]) (by simp; scalar_tac)
  match (names.uleb tooLong 0#usize).match with
  | .ok (value,pos) => some (value.isSome,pos.val)
  | _ => none

-- A one-byte name would borrow the first byte of the next section.
def X84 : Option Bool :=
  match (names.custom_name sample ⟨0#u8,0#usize,0#usize,1#usize⟩).match with
  | .ok opt => some opt.isSome
  | _ => none

-- Narrowing to 32 bits first would make this a one-byte name.
def X85 : Option Bool :=
  match (names.take_name sample 0#usize 1#usize 4294967297#u64).match with
  | .ok opt => some opt.isSome
  | _ => none

private def emit (counted : Bool) (id : Std.U8) (index : Nat) : Option Nat :=
  let input : Slice Std.U8 := .from [0#u8] (by simp; scalar_tac)
  match (names.push_padded counted (alloc.vec.Vec.new _) input
      ⟨id,0#usize,0#usize,1#usize⟩).match with
  | .ok (some (),out) => out.val[index]?.map UScalar.val
  | _ => none

def PaddedCode := emit false 10#u8 0
def PaddedData := emit true 11#u8 1

-- The third candidate is exactly large enough.
def RoomStep : Option Nat :=
  match (extent.code_span 26215#usize).match with
  | .ok span => some span.val
  | _ => none

def X95 : Option Nat :=
  match (memory.Stack.place 1#u64 16#u64 false true).match with
  | .ok (.Ok s) => some s.bottom.val
  | _ => none

private def membership : core.ops.function.FnOnce Bool Unit Bool := ⟨fun b _ => ok b⟩

def X96 : Option Nat :=
  match (memory.Stack.heap_base membership ⟨0#u64,0#u64⟩ 1#u64 true false 16#u64).match with
  | .ok (.Ok base) => some base.val
  | _ => none

def X145 : Option Nat :=
  match (extent.published_data_end 1#u64 16#u64 true).match with
  | .ok n => some n.val
  | _ => none

-- The alignment gap plus the segment consume the final bytes of room.
def ExactFit : Option (Bool × Nat) :=
  match (extent.DataExtent.reserve_aligned ⟨1#u64,20#u64⟩ 4#u32 4#u64).match with
  | .ok (address,d) => some (address.isSome,d.occupied.val)
  | _ => none

-- A maximal section at the largest supported alignment still fits.
def WAS6 : Option Bool :=
  let slots : Slice (Std.U64 × Std.U64) :=
    .from [(63#u64,4294967295#u64)] (by simp; scalar_tac)
  match (memory.visit slots 1#u64).match with
  | .ok (.Ok (),_,_) => some true
  | .ok (.Err _,_,_) => some false
  | _ => none
