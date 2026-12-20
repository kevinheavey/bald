import WasmFaults

/-! Run the extracted Rust at both sides of each limit. Distinguish
expected Rust failure from failure of the model. -/
open Aeneas Aeneas.Std Result

private def lengthAt (x : Std.U8) (n : Nat) (y : List Std.U8)
    (fits : n + y.length ≤ Std.Usize.max := by scalar_tac) : Option (Option Nat × Nat) :=
  let input : Slice Std.U8 := .from (List.replicate n x ++ y) (by simpa using fits)
  match (names.uleb input 0#usize).match with
  | .ok (value,pos) => some (value.map UScalar.val,pos.val)
  | _ => none

#guard lengthAt 255#u8 9 [1#u8] == some (some (2^64-1),10)
#guard lengthAt 128#u8 9 [0#u8] == some (some 0,10)
#guard lengthAt 128#u8 10 [0#u8] == some (none,10)
#guard lengthAt 128#u8 9 [] == some (none,9)

private def custom (n : Std.U8) (limit : Std.Usize) : Option (Option (List Nat × Nat)) :=
  let input : Slice Std.U8 := .from [7#u8,n,97#u8,98#u8] (by scalar_tac)
  match (names.custom_name input ⟨0#u8,0#usize,1#usize,limit⟩).match with
  | .ok part => some (part.map fun (s,p) => (s.val.map UScalar.val,p.val))
  | _ => none

#guard custom 0#u8 3#usize == some (some ([],2))
#guard custom 2#u8 4#usize == some (some ([97,98],4))
#guard custom 2#u8 3#usize == some none
#guard custom 128#u8 2#usize == some none
#guard custom 1#u8 5#usize == some none

private def place (d n : Std.U64) (first pic : Bool) : Option (Option (Nat × Nat)) :=
  match (memory.Stack.place d n first pic).match with
  | .ok (.Ok s) => some (some (s.bottom.val,s.top.val))
  | .ok (.Err _) => some none
  | _ => none

#guard place 18446744073709551615#u64 0#u64 false true == some (some (0,0))
#guard place 1#u64 16#u64 false false == some (some (16,32))
#guard place 16#u64 16#u64 true false == some (some (0,16))
#guard place 18446744073709551615#u64 0#u64 false false == some none
#guard place 18446744073709551600#u64 16#u64 false false == some none
#guard place 0#u64 1#u64 false false == some none

private def heapAt (top reserve limit : Std.U64) (refers defines : Bool) : Option (Option Nat) :=
  let scan : core.ops.function.FnOnce Bool Unit Bool :=
    ⟨fun b _ => if refers then fail .panic else ok b⟩
  match (memory.Stack.heap_base scan ⟨0#u64,top⟩ reserve refers defines limit).match with
  | .ok (.Ok x) => some (some x.val)
  | .ok (.Err _) => some none
  | _ => none

#guard heapAt 0#u64 1#u64 16#u64 true false == some (some 16)
#guard heapAt 0#u64 1#u64 16#u64 false true == some (some 16)
#guard heapAt 0#u64 1#u64 1#u64 false false == some (some 1)
#guard heapAt 32#u64 1#u64 32#u64 false false == some (some 32)
#guard heapAt 16#u64 32#u64 32#u64 false false == some (some 32)
#guard heapAt 0#u64 18446744073709551615#u64 18446744073709551615#u64 true false == some none
#guard heapAt 0#u64 1#u64 15#u64 false true == some none

private def patch (before limit size : Std.U64) : Option (Option Nat × Nat) :=
  match (extent.DataExtent.reserve_aligned ⟨before,limit⟩ 4#u32 size).match with
  | .ok (address,d) => some (address.map UScalar.val,d.occupied.val)
  | _ => none

#guard patch 1#u64 20#u64 4#u64 == some (some 16,20)
#guard patch 1#u64 20#u64 5#u64 == some (none,1)
#guard patch 4294967296#u64 4294967297#u64 1#u64 == some (some (2^32),2^32+1)

private def addressAt (start p n : Std.U64) : Option (Bool × Nat × Nat × Nat) :=
  let slots : Slice (Std.U64 × Std.U64) := .from [(p,n)] (by simp; scalar_tac)
  match (memory.visit slots start).match with
  | .ok (status,out,pos) =>
    match out.val with
    | [(addr,size)] =>
      let success := match status with | .Ok () => true | .Err _ => false
      some (success,addr.val,size.val,pos.val)
    | _ => none
  | _ => none

#guard addressAt 1#u64 63#u64 4294967295#u64 == some (true,2^63,2^32-1,2^63+2^32-1)
#guard addressAt 1#u64 63#u64 4294967296#u64 == some (false,63,2^32,1)
#guard addressAt 18446744073709551615#u64 1#u64 1#u64 == some (false,1,1,2^64-1)
#guard addressAt 18446744073709551614#u64 1#u64 2#u64 == some (false,2^64-2,2,2^64-2)

private def combined : Option (List (Nat × Nat) × Nat) :=
  match (memory.Allocation.include (3#u64,2#u64) 1#u32 7#u64).match with
  | .ok (first,_) =>
    let slots : Slice (Std.U64 × Std.U64) := .from [first,(2#u64,5#u64)] (by simp; scalar_tac)
    match (memory.visit slots 1#u64).match with
    | .ok (.Ok (),out,pos) => some (out.val.map (fun (a,n) => (a.val,n.val)),pos.val)
    | _ => none
  | _ => none

#guard combined == some ([(8,7),(16,5)],21)
