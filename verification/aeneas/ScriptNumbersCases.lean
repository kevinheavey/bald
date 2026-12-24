import ScriptNumber

/-! Short literals whose reading depends on one decision each. -/
open Aeneas Aeneas.Std Result
open bald_script_number
namespace ScriptNumbersCases

private instance : Foreign Unit := ⟨fun _ => ok "",fun _ => ok ""⟩

private def text (n : Std.Usize) (s : List Std.U8) (h : s.length = n.val) : Slice Std.U8 := (Array.make n s h).to_slice

/-- The value and the length of the number at the start of a text; nothing for an error or a symbol. -/
private def read (d : Dialect) (s : Slice Std.U8) : Option (Nat × Nat) :=
  match (scan_for s d).match with
  | .ok (.Ok (some (v,n))) => some (v.val,n.val)
  | _ => none

/-- `1bd+`, where both letters give a radix. -/
def LAY5 : Option (Nat × Nat) := read .Gnu (text 4#usize [49#u8,98#u8,100#u8,43#u8] rfl)
/-- `17o`, which starts with a C number. -/
def NumberLonger : Option (Nat × Nat) := read .Gnu (text 3#usize [49#u8,55#u8,111#u8] rfl)
/-- `010`. -/
def NumberOctal : Option (Nat × Nat) := read .Gnu (text 3#usize [48#u8,49#u8,48#u8] rfl)
/-- `$1K`. -/
def NumberName : Option (Nat × Nat) := read .Gnu (text 3#usize [36#u8,49#u8,75#u8] rfl)
/-- `$` and `2^64` in hex. -/
def NumberLarge : Option (Nat × Nat) :=
  read .Gnu (text 18#usize [36#u8,49#u8,48#u8,48#u8,48#u8,48#u8,48#u8,48#u8,48#u8,48#u8,48#u8,48#u8,48#u8,48#u8,48#u8,48#u8,48#u8,48#u8] rfl)
/-- `1x` for lld, which is no number. -/
def NumberWord : Option (Nat × Nat) := read .Lld (text 2#usize [49#u8,120#u8] rfl)

end ScriptNumbersCases
