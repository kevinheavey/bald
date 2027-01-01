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

def run (s : Step) (removed : Bool) : Option (core.result.Result Unit bald_failure.Failure × Step) :=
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

/-! ## Whole layouts -/

/-- RELRO protects sections with the entry size 1 here, and those with the entry size 8 are lazy. -/
def traits (s : bald_layout_merge_types.OutputSection) : plain.Traits := ⟨s.entsize == 1#u64,s.entsize == 8#u64⟩

def test : core.ops.function.Fn Unit bald_layout_merge_types.OutputSection plain.Traits :=
  ⟨⟨⟨fun _ s => ok (traits s)⟩,fun _ s => ok (traits s,())⟩,fun _ s => ok (traits s)⟩

def load (flags : Std.U32) (first last : Std.Usize) : bald_layout_placement.Segment :=
  { flags, first, last, vaddr := 0#u64, paddr := 0#u64, offset := 0#u64, filesz := 0#u64, memsz := 0#u64, align := 0#u64 }

/-- Three sections, the last two in one LOAD. The headers end at 0x10200. The
result has the address, file offset and size of each section, then the
address, file offset, sizes and alignment of each LOAD. -/
def laid (a b c : bald_layout_merge_types.OutputSection) (flags : Std.U32 := 5#u32) (offset : Std.U64 := 512#u64)
    (apart : Bool := false) : Option (List (Nat × Nat × Nat) × List (List Nat)) :=
  match (plain.layout test (.from [a,b,c] (by scalar_tac)) (.from [0#u32,1#u32,2#u32] (by scalar_tac))
    (.from [load flags 0#usize 0#usize,load 6#u32 1#usize 2#usize] (by scalar_tac)) 65536#u64 ⟨66048#u64,offset,none,0#u64⟩
    { pages := ⟨4096#u64,4096#u64⟩, separate := .Code, relro := true, lazy := 24#u64, bss := some 2#usize, word := 8#u64, apart } ()).match with
  | .ok (.Ok _,ss,gs,_) => some (ss.val.map fun s => (s.addr.val,UScalar.val (ty := .U64) s.offset,s.size.val),
      gs.val.map fun g => [g.vaddr.val,g.offset.val,g.filesz.val,g.memsz.val,g.align.val])
  | _ => none

def text := «section» 6#u64 100#u64 16#u64 false
def data (size : Std.U64) := «section» 3#u64 size 8#u64 false
def bss := «section» 3#u64 13#u64 4#u64 true
def strict : bald_layout_merge_types.OutputSection := { data 20#u64 with align := 4096#u64 }
def wide : bald_layout_merge_types.OutputSection := { bss with align := 16384#u64 }
def fixed (size : Std.U64) : bald_layout_merge_types.OutputSection := { data size with entsize := 1#u64 }
def lazy (size : Std.U64) : bald_layout_merge_types.OutputSection := { data size with entsize := 8#u64 }

/-- A first LOAD without the headers starts a page of the file too. -/
def LoadApart := laid text (data 20#u64) bss (apart := true)
/-- Both programs may share a page of the file, but a strict first section moves the file offset with it. -/
def LoadStrict := laid text strict bss (flags := 4#u32)
/-- Address and file offset agree modulo an alignment above the page size. -/
def LoadWide := laid text (data 20#u64) wide (offset := 4608#u64) (apart := true)
/-- RELRO at the end of a LOAD takes the whole page. -/
def LoadRelro := laid text (fixed 20#u64) { bss with entsize := 1#u64 }
/-- A lazy GOT smaller than its header has none. -/
def LoadShort := laid text (lazy 16#u64) bss
/-- The header of a lazy GOT ends a page. -/
def LoadLazy := laid text (fixed 20#u64) (lazy 40#u64)
/-- `.bss` ends on a whole word. -/
def LoadWords := laid text (data 18#u64) bss
/-- Only `.bss` grows. -/
def LoadGrow := laid text (data 20#u64) bss
/-- A LOAD has the strictest alignment of its sections. -/
def LoadStrictest := LoadGrow
/-- Only the first LOAD maps the headers. -/
def LoadSecond := LoadGrow

/-- Headers that no section shares get a LOAD that holds nothing else. -/
def LoadHeader : Option (List Nat) := match (plain.header_load 65536#u64 624#u64).match with
  | .ok h => some [h.flags.val,h.first.val,h.last.val,h.vaddr.val,h.offset.val,h.filesz.val,h.memsz.val]
  | _ => none

/-- The same sections with an image base of 0x10100, which moves down to a page boundary, so the headers end
0x100 bytes later in the file than 0x1f0. The result has the base, then the address, file offset and file size of each LOAD. -/
def HeadSkew : Option (Nat × List (List Nat)) :=
  match (plain.layout_with_headers (.from [text,data 20#u64,bss] (by scalar_tac)) (.from [0#u32,1#u32,2#u32] (by scalar_tac))
    ⟨.from [load 5#u32 0#usize 0#usize,load 6#u32 1#usize 2#usize] (by scalar_tac)⟩ 65792#u64 ⟨66288#u64,496#u64,none,0#u64⟩
    { pages := ⟨4096#u64,4096#u64⟩, separate := .Code, relro := true, lazy := 24#u64, bss := some 2#usize, word := 8#u64, apart := true }
    false).match with
  | .ok (.Ok _,_,gs,base,_) => some (base.val,gs.val.map fun g => [g.vaddr.val,g.offset.val,g.filesz.val])
  | _ => none

/-- The LOAD of the headers comes first. -/
def HeadFirst := HeadSkew

/-- A `.got.plt` without bytes in the file has no header to protect. -/
def HeadLazy : Option (Bool × Bool) :=
  let got (nobits : Bool) : bald_layout_merge_types.OutputSection := { «section» 3#u64 40#u64 8#u64 nobits with
    «name» := .from [46#u8,103#u8,111#u8,116#u8,46#u8,112#u8,108#u8,116#u8] (by scalar_tac), inputs := 16#u8 }
  match (relro.has_lazy_header (got false)).match,(relro.has_lazy_header (got true)).match with
  | .ok a,.ok b => some (a,b)
  | _,_ => none

/-- RELRO starts 16 bytes into the second section, which has bytes in the file. -/
def RelroFile : Option Nat :=
  let at_ (nobits : Bool) (addr offset : Std.U64) : bald_layout_merge_types.OutputSection :=
    { «section» 3#u64 64#u64 8#u64 nobits with addr, offset }
  match (relro.file_offset (.from [at_ true 8192#u64 512#u64,at_ false 8192#u64 4096#u64] (by scalar_tac)) 8208#u64 4096#u64).match with
  | .ok r => some (UScalar.val (ty := .U64) r)
  | _ => none

/-- Where the RELRO range starts after a layout of these three sections. -/
def start (a b c : bald_layout_merge_types.OutputSection) : Option (Option Nat) :=
  match (plain.layout test (.from [a,b,c] (by scalar_tac)) (.from [0#u32,1#u32,2#u32] (by scalar_tac))
    (.from [load 5#u32 0#usize 0#usize,load 6#u32 1#usize 2#usize] (by scalar_tac)) 65536#u64 ⟨66048#u64,512#u64,none,0#u64⟩
    { pages := ⟨4096#u64,4096#u64⟩, separate := .Code, relro := true, lazy := 24#u64, bss := some 2#usize, word := 8#u64, apart := false } ()).match with
  | .ok (.Ok _,_,_,c) => some (c.relro_start.map (·.val))
  | _ => none

/-- The header of a lazy GOT after other protected data does not move the start. -/
def RelroStart := start text (fixed 20#u64) (lazy 40#u64)

/-- The ranks of a `.toc` on x86-64, and of `.igot` with eager binding. -/
def link : relro.RankRules := { lld := false, now := true, scripted := false, ppc64 := false, ppc32 := false, aarch64 := false }

def final (word : Slice Std.U8) (r : Std.U32) : Option Nat :=
  match (relro.linked_rank r word 3#u64 1#u32 link).match with
  | .ok a => some a.val
  | _ => none

def ForeignToc := final (Array.make 4#usize [46#u8,116#u8,111#u8,99#u8]).to_slice 34#u32
def EagerSlots := final (Array.make 5#usize [46#u8,105#u8,103#u8,111#u8,116#u8]).to_slice 37#u32

/-- An empty `.bss` comes before the one that GNU ld pads. -/
def PadEmpty : Option (Option Nat) :=
  let bss (size : Std.U64) : bald_layout_merge_types.OutputSection := { «section» 3#u64 size 8#u64 true with
    «name» := (Array.make 4#usize [46#u8,98#u8,115#u8,115#u8]).to_slice }
  match (plain.padded_bss (.from [text,bss 0#u64,bss 20#u64] (by scalar_tac)) 8#u64).match with
  | .ok r => some (r.map (·.val))
  | _ => none

end SectionStepCases
