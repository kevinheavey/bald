import PeDelayImport

/-! Delay imports of `f` and ordinal 7 from `d`. -/
open Aeneas Aeneas.Std Result bald_pe_delay_import
namespace DelayCases

def text (b : Std.U8) : bstr.bstring.BString := ⟨alloc.vec.Vec.from [b] (by scalar_tac)⟩

/-- Bald's plan for x64, with the copy of the slots. -/
def dlls : Slice Dll := Slice.from [{
  descriptor := 0#u64, module := 0#u64, iat := 8#u64, int := 64#u64, unload := some 96#u64, resolver := 0#u64,
  «name» := text 100#u8, name_off := 92#u64,
  imports := alloc.vec.Vec.from [⟨text 102#u8,5#u16,false,88#u64,120#u64⟩,⟨text 103#u8,7#u16,true,0#u64,132#u64⟩]
    (by scalar_tac)}] (by scalar_tac)

def places : write.Places := ⟨0x1000#u64,0x2000#u64,0x3000#u64,0x4000#u64,0x400000#u64,0x5000#u64⟩

def blank (n : Nat) (h : n ≤ 200) : Slice Std.U8 := Slice.from (List.replicate n 0#u8) (by simp; scalar_tac)

def bytes (m : Result (core.result.Result Unit write.Fault × Slice Std.U8)) (first count : Nat) : Option (List Nat) :=
  match m.match with
  | .ok (.Ok (),out) => some (((out.val.map (·.val)).drop first).take count)
  | _ => none

def code (machine : Machine) := bytes (write.code (blank 160 (by decide)) dlls places machine)

/-- The place for the handle, in the row. -/
def DelayRow := bytes (write.tables (blank 120 (by decide)) dlls places .Amd64) 8 4

/-- The first slot. -/
def DelayStub := bytes (write.slots (blank 32 (by decide)) dlls places .Amd64) 8 8

/-- The first x64 thunk. -/
def DelayReach := code .Amd64 120 12

/-- The second x86 thunk takes the address of the second slot. -/
def DelaySlot := code .I386 132 5

/-- The first ARM64 thunk. -/
def DelayPage := code .Arm64 120 4

/-- The exception row of the x64 resolver. -/
def DelayUnwind : Option (List Nat) :=
  match (write.unwind (alloc.vec.Vec.new Std.U8) dlls places .Amd64).match with
  | .ok (.Ok (),out) => some (out.val.map (·.val))
  | _ => none

/-- The addresses in x86 code. -/
def DelayMoved : Option (List Nat) :=
  match (write.moved (alloc.vec.Vec.new (Std.U64 × Std.U16)) dlls places .I386).match with
  | .ok (.Ok (),out) => some ((out.val.take 3).map (·.1.val))
  | _ => none

/-! ## The planner -/

private def word (s : String) : bstr.bstring.BString :=
  ⟨alloc.vec.Vec.from ((s.toList.map fun c => ⟨BitVec.ofNat _ c.toNat⟩).take 9) (by simp only [List.length_take]; scalar_tac)⟩

private def said (n : bstr.bstring.BString) : String := String.ofList (n.bytes.val.map fun b => Char.ofNat b.val)

private def needs (symbol called : String) (hint : Std.U16) (by_ordinal : Bool := false) : bald_pe_delay_import.bald_pe_import.Needed :=
  ⟨word "",word symbol,word called,hint,by_ordinal⟩

/-- Two libraries, with two names and a number. -/
def groups : Slice (bstr.bstr.BStr × alloc.vec.Vec bald_pe_delay_import.bald_pe_import.Needed) :=
  .from [((word "a.dll").bytes.deref,.from [needs "f" "ff" 2#u16,needs "g" "gg" 1#u16] (by simp; scalar_tac)),
    ((word "b.dll").bytes.deref,.from [needs "n" "" 9#u16 true] (by simp; scalar_tac))] (by simp; scalar_tac)

/-- The plan with control flow guard, whose thunks start at multiples of 16. -/
def planned : Option Plan := match (place.place groups .Amd64 true).match with
  | .ok (.Ok t) => some t
  | _ => none

/-- The directory with its rows and lookup tables. -/
def DelayRows := planned.map fun t => (t.directory_size.val,t.dlls.val.map fun d => (d.descriptor.val,d.int.val))
def DelayLookups := DelayRows
/-- The sizes of the read-only and the writable data, and where the handles and slots are. -/
def DelayHandles := planned.map fun t => (t.size.val,t.writable_size.val,t.dlls.val.map fun d => (d.module.val,d.iat.val))
def DelaySlots := DelayHandles
def DelayTables := DelayHandles
def DelaySymbols := planned.map fun t => t.slots.entries.map fun e => (said e.1,e.2.val)
/-- Hints and the libraries' names. -/
def DelayHints := planned.map fun t => (t.size.val,t.dlls.val.map fun d => (d.name_off.val,d.imports.val.map fun i => i.hint_name_off.val))
def DelayNames := DelayHints
def DelayDirectory := DelayHints
/-- The thunks and the resolver of each library. -/
def DelayThunks := planned.map fun t => (t.text_size.val,t.dlls.val.map fun d => (d.imports.val.map fun i => i.thunk.val,d.resolver.val))
def DelayResolvers := DelayThunks

end DelayCases
