import PeDriverLldOptions

/-! Header bits and function padding. -/
open Aeneas Aeneas.Std Result bald_pe_driver_lld_options
namespace PeHeaderCases

/-- Settings to start from. -/
instance : Inhabited bald_args_pe.PeArgs := ⟨by
  repeat' first
    | exact false | exact "" | exact none | exact alloc.vec.Vec.new _ | exact 0#u8 | exact 0#u16 | exact 0#u32 | exact 0#u64
    | constructor!⟩

def value {α : Type} (r : Result α) : Option α := match r.match with | .ok a => some a | _ => none

def NoBind := (value (dll_characteristics default true true)).map (·.val)

instance : Inhabited bald_coff.CoffObject := ⟨by
  repeat' first
    | exact false | exact "" | exact none | exact alloc.vec.Vec.new _ | exact Slice.new _ | exact 0#u16 | exact 0#u32 | exact 0#usize
    | constructor!⟩

/-- An object with the flags of its compile record. -/
def object (flags : Std.U32) : bald_coff.CoffObject := {(default : bald_coff.CoffObject) with origin := some flags, hotpatch_padding := 11#u32}

def padded (asked : bald_args_pe.FunctionPadding) (flags : Std.U32) : Option (List Nat) := value do
  let (_,objects) ← function_padding (Slice.from [object flags] (by simp; scalar_tac)) {(default : bald_args_pe.PeArgs) with function_pad_min := asked} 0x8664#u16
  ok (objects.val.map (·.hotpatch_padding.val))

def PaddingBytes := padded (.Bytes 4294967295#u32) 0x4000#u32
def PaddingMark := padded .MachineDefault 0x4000#u32

end PeHeaderCases
