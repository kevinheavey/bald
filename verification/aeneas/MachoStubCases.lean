import MachoLinkImage

/-! Stubs whose address arithmetic wraps, or whose slot is just out of range. -/
open Aeneas Aeneas.Std Result bald_macho_link_image bald_macho_link_image.bald_macho_stubs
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

/-- The word at `k` of a selector stub. -/
def selector (made : Result (Slice Std.U8)) (k : Nat) : Option Nat :=
  match made.match with
  | .ok out => some (word out.val k)
  | _ => none

def SelectorBranch : Option (Option Nat) :=
  match (encode_objc_stub_small buffer 0#usize 0#u64 0#u64 10#u64).match with
  | .ok (.Ok _,out) => some (some (word out.val 8))
  | .ok _ => some none
  | _ => none
def SelectorNext := selector (write_objc_stub_x86_64 buffer 0#usize 0#u64 7#u64 13#u64) 3
def SelectorPool := selector (write_objc_stub_arm buffer 0#usize 0#u64 12#u64 24#u64) 28

/-! ### Two entries of a section -/

def two {T : Type} (a b : T) : Slice T := Array.to_slice (Array.make 2#usize [a,b])
def observed {T : Type} (r : Result T) : Option T := match r.match with | .ok x => some x | _ => none

/-- No cells but one at 0x4000 for name 3 and one at 0x4008 for name 4. -/
def cells : bald_macho_core.Imports where
  stub _ := none
  thumb_tails _ := none
  interwork := ⟨[]⟩
  weak_stub _ := none
  objc_stub _ := none
  got n := if n = 3#u32 then some 0x4000#u64 else if n = 4#u32 then some 0x4008#u64 else none
  names _ := false
  tlv _ := none
  local_got _ := none
  local_got_symbol := ⟨[]⟩
  tlv_symbol := ⟨[]⟩

/-- A cell for a name, then one for a symbol that only its object sees. -/
def CellPlace : Option (Option Nat × List Nat) := observed do
  let (t,own) ← addresses.place_owned (fun _ => none) ⟨[]⟩ (two 3#u32 4#u32,two none (some ⟨0#u32,1#u32⟩)) (0x100#u64,8#u64)
  ok ((t 3#u32).map (·.val),own.entries.map (·.2.val))

/-- Name 3 is another image's. -/
def StubWeak : Option (Option Nat × Option Nat) := observed do
  let x ← addresses.place_stubs cells (two 3#u32 4#u32) (0x100#u64,12#u64) (fun n => n = 3#u32)
  ok ((x.weak_stub 3#u32).map (·.val),(x.weak_stub 4#u32).map (·.val))

/-- The distance in the second of two stubs for x86-64. -/
def StubNumber : Option Nat := observed do
  let text ← toStr "__stubs" |> alloc.string.String.Insts.CoreConvertFromShared0Str.from
  let out : bald_macho_core.OutSec := ⟨text,text,0#u32,0#u32,⟨12#u64,0#u64⟩,0x1000#u64,0#u32,false,0#u32,0#u32,alloc.vec.Vec.new _⟩
  let (_,bytes) ← image.write_stubs buffer .X86_64 (some 0#u32,0x1000#u64) 6#usize (two 3#u32 4#u32) cells (Array.to_slice (Array.make 1#usize [out]))
  ok (word bytes.val 8)

end MachoStubCases
