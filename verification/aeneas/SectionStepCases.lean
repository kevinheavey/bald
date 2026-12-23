import LayoutBuiltinStep

/-! Single sections at small addresses. -/
open Aeneas Aeneas.Std Result bald_layout_builtin_step
namespace SectionStepCases

def «section» (flags size align : Std.U64) (nobits : Bool) : bald_layout_merge_types.OutputSection :=
  { «name» := Slice.new Std.U8, flags, sh_type := if nobits then 8#u32 else 1#u32, script_command := none, align
    size, entsize := 0#u64, addr := 0#u64, lma := 0#u64, offset := 0#u64, rank := 0#u16, mbind_node := 0#u16
    inputs := 0#u8, script_name_primary := false, backend_metadata := 0#u8, script_input_policy := 0#u8 }

/-- A segment that maps file offset 0x100 at 0x1100, with its cursors at 0x1108. -/
def step (flags size align : Std.U64) (nobits : Bool) : Step :=
  { «section» := «section» flags size align nobits, magic := .Normal, page := 4096#u64, relro := false
    segment_address := 4352#u64, segment_offset := 256#u64, address := 4360#u64, offset := 264#u64
    relro_start := none, relro_end := 0#u64, previous_relro := false, wrote_writable := false, tbss_cursor := none }

def run (s : Step) (removed : Bool) : Option (Option Unit × Step) :=
  match (place_label s removed).match with
  | .ok r => some r
  | _ => none

/-- Section address and file offset, then both cursors. -/
def spots (s : Step) : List Nat :=
  [s.section.addr.val,UScalar.val (ty := .U64) s.section.offset,s.address.val,s.offset.val]

/-- `-n` moves the first writable section to the same place in a fresh page. -/
def StepGap : Option (List Nat) :=
  (run {step 3#u64 16#u64 8#u64 false with magic := .NMagic} false).map (spots ·.2)

/-- Leaving a RELRO run starts a page. -/
def StepExit : Option (List Nat) :=
  (run {step 3#u64 16#u64 8#u64 false with previous_relro := true} false).map (spots ·.2)

/-- After NOBITS the file cursor lags and catches up with the mapping. -/
def StepFile : Option (List Nat) :=
  (run {step 3#u64 16#u64 8#u64 false with address := 4608#u64} false).map (spots ·.2)

/-- `.tbss` moves only the thread cursor. -/
def StepThread : Option (Option Nat × Nat) :=
  (run (step 1027#u64 16#u64 32#u64 true) false).map fun r => (r.2.tbss_cursor.map (·.val),r.2.address.val)

/-- A removed `.tbss` leaves the thread cursor alone. -/
def StepRemoved : Option (Option Nat × Nat) :=
  (run (step 1027#u64 16#u64 32#u64 true) true).map fun r => (r.2.tbss_cursor.map (·.val),r.2.section.addr.val)

/-- A RELRO section away from the first run does not extend it. -/
def StepRun : Option (Option Nat × Nat) :=
  (run {step 3#u64 16#u64 8#u64 false with relro := true, relro_start := some 256#u64, relro_end := 512#u64}
    false).map fun r => (r.2.relro_start.map (·.val),r.2.relro_end.val)

/-- The protection page is smaller than the LOAD page. -/
def X109 : Option (Nat × Nat) :=
  match (Pages.lazy_got ⟨65536#u64,4096#u64⟩ 4360#u64 264#u64 24#u64).match with
  | .ok (.Ok _,address,offset) => some (address.val,offset.val)
  | _ => none

end SectionStepCases
