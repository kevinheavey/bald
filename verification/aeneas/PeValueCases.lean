import ArgsPeValues

/-! Function padding, one-choice switches and MinGW version components. -/
open Aeneas Aeneas.Std Result bald_args_pe_values
namespace PeValueCases

/-- Settings to start from. -/
instance : Inhabited bald_args_pe.PeArgs := ⟨by
  repeat' first
    | exact false | exact "" | exact none | exact alloc.vec.Vec.new _ | exact 0#u8 | exact 0#u16 | exact 0#u32 | exact 0#u64
    | constructor!⟩

def value {α : Type} (r : Result α) : Option α := match r.match with | .ok a => some a | _ => none

/-- The stored count; the machine's default is `none`. -/
def padding (word : Str) : Option (Bool × Option Nat) := value do
  let (r,slot) ← set_function_padding .Disabled (some word)
  ok (match r with | .Ok _ => true | .Err _ => false,match slot with | .Bytes n => some n.val | _ => none)

def PaddingLargest := (padding (toStr "0xffffffff"),padding (toStr "4294967296"))

def SwitchSlot := value do
  let (_,pe) ← switch (toStr "nxcompat") none default
  ok (pe.header.nx_compat,pe.header.high_entropy_va)

def VersionKept := value do
  let start : bald_args_pe.PeArgs := default
  let start := {start with header := {start.header with subsystem_version := (6#u16,0#u16),mingw_subsystem_version := (6#u16,0#u16)}}
  let pe ← mingw.name_versions start (some 8#u16) (some 3#u16) true
  let pe ← mingw.VersionComponent.set .SubsystemMinor pe 12#u16 true
  ok (pe.header.subsystem_version.1.val,pe.header.subsystem_version.2.val)

def BaseFront := value do
  let r ← numbers false (toStr "0x10,8")
  ok (match r with | .Ok (n,_) => some n.val | .Err _ => none)

end PeValueCases
