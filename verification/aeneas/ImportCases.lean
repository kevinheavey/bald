import PeImport

/-! Small observations of the planner and writer of import tables. The writer's table: `b.dll` with the import `f`, hint 7, and the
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

/-! ## The planner -/

private def word (s : String) : bstr.bstring.BString :=
  ⟨alloc.vec.Vec.from ((s.toList.map fun c => ⟨BitVec.ofNat _ c.toNat⟩).take 9) (by simp only [List.length_take]; scalar_tac)⟩

private def said (n : bstr.bstring.BString) : String := String.ofList (n.bytes.val.map fun b => Char.ofNat b.val)

/-- An import with its library, symbol, name and hint, or its number. -/
def needs (library symbol called : String) (hint : Std.U16) (by_ordinal : Bool := false) : Needed :=
  ⟨word library,word symbol,word called,hint,by_ordinal⟩

/-- Two libraries, one of them in two spellings. -/
def sample : Slice Needed := .from [needs "a.dll" "g" "gg" 1#u16,needs "b.dll" "n" "" 9#u16 true,needs "A.dll" "f" "ff" 2#u16] (by simp; scalar_tac)

/-- What a plan has: size, rows, first slot, each symbol's slot, and for each library its name, row, tables, place of the name and the places of
its hints. -/
def shown (r : Result (core.result.Result Idata Fault)) :
    Option (Nat × Nat × Nat × List (String × Nat) × List (String × Nat × Nat × Nat × Nat × List (String × Nat))) :=
  match r.match with
  | .ok (.Ok t) => some (t.size.val,t.dir_size.val,t.iat_off.val,t.iat_slots.entries.map fun e => (said e.1,e.2.val),
      t.dlls.val.map fun d => (said d.name,d.descriptor_off.val,d.ilt_off.val,d.iat_off.val,d.name_rva_off.val,
        d.imports.val.map fun i => (said i.name,i.hint_name_off.val)))
  | _ => none

def plan := shown (plan_inner false sample 8#u64)

/-- The same plan for a table that starts at the fourth of eight bytes, so that its tables move by four. -/
def moved_plan := shown (do
  let r ← plan_inner false sample 8#u64
  match r with
  | .Ok t =>
    let u ← Idata.align_tables t 4#u64
    ok (.Ok u)
  | .Err e => ok (.Err e))

/-- Rows from 40 on, slots from 100 and the rest from 200, in a table that has others. -/
def ImportMixed := (shown (plan_mixed_inner sample 40#u64 100#u64 200#u64 8#u64 false)).map fun p => p.2.2.2.2.map fun d => (d.2.1,d.2.2.1)
def ImportLibraries := plan.map fun p => p.2.2.2.2.map fun d => (d.1,d.2.2.2.2.2.map (·.1))
def ImportEnds := plan.map fun p => (p.2.1,p.2.2.2.2.map fun d => (d.2.1,d.2.2.1))
def ImportFirst := plan.map fun p => (p.2.2.1,p.2.2.2.2.map fun d => d.2.2.2.1)
def ImportSymbols := plan.map fun p => p.2.2.2.1
def ImportTexts := plan.map fun p => (p.1,p.2.2.2.2.map fun d => (d.2.2.2.2.1,d.2.2.2.2.2))
def ImportStrings := ImportTexts
def ImportWidth := ImportFirst
def ImportShift := moved_plan.map fun p => (p.1,p.2.2.1,p.2.2.2.2.map fun d => (d.2.2.1,d.2.2.2.1))
def ImportCarried := moved_plan.map fun p => p.2.2.2.2.map fun d => d.2.2.2.2.2
def ImportAlong := moved_plan.map fun p => p.2.2.2.2.map fun d => d.2.2.2.2.1
def ImportStart := ImportShift

end ImportCases
