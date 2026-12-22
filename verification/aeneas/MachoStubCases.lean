import MachoStubs

/-! Stubs whose address arithmetic wraps, or whose slot is just out of range. -/
open Aeneas Aeneas.Std Result bald_macho_stubs
namespace MachoStubCases

def word (l : List Std.U8) (k : Nat) : Nat :=
  ((l.drop k).take 4).foldr (fun b rest => b.val + 256 * rest) 0

def buffer : Slice Std.U8 := Array.to_slice (Array.repeat 32#usize 0#u8)

/-- The word at `k` of an import stub, or none if the encoder refuses it. -/
def stub (arch : bald_macho_core.Arch) (at_ slot : Std.U64) (k : Nat) : Option (Option Nat) :=
  match (encode_stub buffer arch 0#usize at_ slot).match with
  | .ok (some _,out) => some (some (word out.val k))
  | .ok (none,_) => some none
  | _ => none

def StubPages := stub .Arm64 0x7ffffffffffff000#u64 0x8000000000000000#u64 0
def StubRange := stub .Arm64 0#u64 0x100000000#u64 0
def StubDelta := stub .X86_64 0x7ffffffffffffff8#u64 0x8000000000000000#u64 2
def StubPool := stub .Arm 0#u64 32#u64 12
def StubDispatcher : Option Nat :=
  match (write_objc_stub buffer 0#usize 0xfffffffffffffffc#u64 0#u64 0#u64).match with
  | .ok out => some (word out.val 8)
  | _ => none

end MachoStubCases
