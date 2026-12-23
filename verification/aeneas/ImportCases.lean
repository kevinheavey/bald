import PeImport

/-! A small import table: `b.dll` with the import `f`, hint 7, and the
import of number 9. -/
open Aeneas Aeneas.Std Result bald_pe_import
namespace ImportCases

def text (l : List Std.U8) (h : l.length ≤ 255) : bstr.bstring.BString :=
  ⟨alloc.vec.Vec.from l (by scalar_tac)⟩

def named : ImportPlan := ⟨text [102#u8] (by decide),7#u16,false,88#u64⟩
def numbered : ImportPlan := ⟨text [] (by decide),9#u16,true,0#u64⟩

def dll : DllPlan :=
  ⟨0#u64,text [98#u8] (by decide),40#u64,64#u64,92#u64,alloc.vec.Vec.from [named,numbered] (by scalar_tac)⟩

/-- With the address table at `iat`. -/
def table (iat : Std.U64) : Idata :=
  ⟨96#u64,0#u64,40#u64,iat,24#u64,⟨[]⟩,.Pe32Plus,alloc.vec.Vec.from [{ dll with iat_off := iat }] (by scalar_tac),false⟩

def bytes (v : List Std.U8) : List Nat := v.map (·.val)

/-- A new table. -/
def ImportRow : Option (List Nat) :=
  match (write_inner (table 64#u64) 0x1000#u64).match with
  | .ok (.Ok out) => some (bytes out.val)
  | _ => none

/-- The address table at 0x2000. -/
def ImportSlots : Option (List Nat) :=
  match (write_apart (table 0#u64) 0x1000#u64 0x2000#u64).match with
  | .ok (.Ok out) => some (bytes out.iat.val)
  | _ => none

/-- The names, over bytes that were not zero. -/
def ImportName : Option (List Nat) :=
  match (write_into_inner (table 64#u64) 0x1000#u64
      (alloc.vec.Vec.from (List.replicate 97 1#u8) (by scalar_tac)).deref).match with
  | .ok (.Ok _,out) => some (bytes (out.val.drop 88))
  | _ => none

/-- The library's name is past 4 GiB, so the section stays as it was. The empty
row would start at byte 20. -/
def ImportFailure : Option (List Nat) :=
  match (write_into_inner (table 64#u64) 0xFFFFFFB0#u64
      (alloc.vec.Vec.from (List.replicate 97 1#u8) (by scalar_tac)).deref).match with
  | .ok (.Err _,out) => some (bytes ((out.val.drop 16).take 8))
  | _ => none

end ImportCases
