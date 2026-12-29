import BinaryRead

/-! Numbers at the limits of 64 bits, and one of three bytes that all announce another. -/
open Aeneas Aeneas.Std Result bald_binary_read
namespace WasmNumberCases

def number {α β : Type} (value : α → Int) (r : Result (core.result.Result α β × Std.Usize)) : Option Int × Nat :=
  match r.match with
  | .ok (.Ok v,p) => (some (value v),p.val)
  | .ok (.Err _,p) => (none,p.val)
  | _ => (none,0)

/-- `n` bytes 128 and then `b`. -/
def padded (n : Nat) (b : Std.U8) (h : n < 100) : Slice Std.U8 := .from (List.replicate n 128#u8 ++ [b]) (by simp; scalar_tac)

/-- 2^64 -/
def NumberLimit := number (fun v : Std.U64 => (v.val : Int)) (leb128.read_uleb128 (padded 9 2#u8 (by decide)) 0#usize)
/-- -2^62 in nine bytes -/
def NumberSign := number (fun v : Std.I64 => v.val) (leb128.read_sleb128 (padded 8 64#u8 (by decide)) 0#usize)
def NumberShort : Option (Nat × Nat) :=
  match (leb128.uleb128_2_or_3 (padded 2 128#u8 (by decide)) 0#usize).match with
  | .ok (some (v,n)) => some (v.val,n.val)
  | _ => none

end WasmNumberCases
