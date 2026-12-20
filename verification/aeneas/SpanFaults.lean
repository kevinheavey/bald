import ElfReplaceSpans

/-! Execute a reservation, then try another allocation in the selected
area. The original RELRO boundary determines which cursor to inspect. -/
open Aeneas Aeneas.Std Result bald_elf_replace_spans cursor
namespace AllocationExamples

abbrev Observed :=
  Option Nat × Nat × Nat × Nat × Nat × Option Nat × Nat × Nat

def address : core.result.Result Std.U64 String → Option Nat
  | .Err _ => none
  | .Ok x => some x.val

def observe (r d : Cursor) (n a more : Std.U64) : Option Observed :=
  match (Cursor.reserve_template r d n a).match with
  | .ok (answer,u,v) =>
    let area := if r.end = 0#u64 then v else u
    match (area.take more 8#u64).match with
    | .ok (next,after) =>
      some (address answer,u.next.val,u.end.val,v.next.val,v.end.val,
        address next,after.next.val,after.end.val)
    | _ => none
  | _ => none

def empty : Cursor := ⟨0#u64,0#u64⟩
def protectedArea : Cursor := ⟨4#u64,32#u64⟩
def ordinary : Cursor := ⟨16#u64,88#u64⟩

def X139 := observe protectedArea ordinary 8#u64 8#u64 16#u64
def RelroFirst := observe protectedArea ordinary 8#u64 8#u64 16#u64
def MinWord := observe empty ⟨0#u64,20#u64⟩ 8#u64 1#u64 12#u64
def EmptyTls := observe empty ⟨8#u64,8#u64⟩ 0#u64 1#u64 0#u64
def TailFit := observe empty ⟨8#u64,16#u64⟩ 8#u64 8#u64 0#u64
def PrefixFit := observe empty ⟨1#u64,40#u64⟩ 8#u64 16#u64 24#u64

def RoomFit : Option (Option (Nat × Nat × Nat)) :=
  let a : core.num.nonzero.NonZero Std.U64 core.num.niche_types.NonZeroU64Inner :=
    core.num.nonzero.NonZeroU64.MIN
  match (Room.place ⟨8#u64,4#u64⟩ 8#u64 a).match with
  | .ok v => some (v.map fun (p,r) => (p.val,r.start.val,r.size.val))
  | _ => none

def OpenFull : Option (Option (Nat × Nat)) :=
  match (Cursor.new 4#u64 8#u64 8#u64).match with
  | .ok (.Ok c) => some (some (c.next.val,c.end.val))
  | .ok (.Err _) => some none
  | _ => none

end AllocationExamples
