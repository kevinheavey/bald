import BinaryRead

/-! A field that ends with the slice, and one stored inside it. -/
open Aeneas Aeneas.Std Result bald_binary_read
namespace FieldAccessCases

def four : Slice Std.U8 := (Array.make 4#usize [1#u8,2#u8,3#u8,4#u8]).to_slice

def value (r : Result (Option Std.U16)) : Option (Option Nat) :=
  match r.match with
  | .ok v => some (v.map (·.val))
  | _ => none

/-- `put_at` asks its byte order for nothing but `ENDIAN`. -/
def little : endian.ByteOrder Std.U8 where
  ENDIAN := ok .Little
  BIG := ok false
  coremarkerCopyInst := core.marker.CopyU8
  get _ _ := fail .panic
  put _ _ _ := fail .panic
  get_at _ _ _ := fail .panic
  put_at _ _ _ _ _ := fail .panic
  read _ _ _ := fail .panic
  get16 _ := fail .panic
  get32 _ := fail .panic
  get64 _ := fail .panic
  put16 _ _ := fail .panic
  put32 _ _ := fail .panic
  put64 _ _ := fail .panic

def FieldLast := value (endian.Endian.read16 .Little four 2#usize)
def stored : Result (Slice Std.U8) :=
  endian.ByteOrder.put_at.default little U16.Insts.Bald_binary_readEndianIntArrayU82TryFromSliceError
    (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) four 1#usize 1286#u16

def FieldStored : Option (List Nat) :=
  match stored.match with
  | .ok out => some (out.val.map (·.val))
  | _ => none

end FieldAccessCases
