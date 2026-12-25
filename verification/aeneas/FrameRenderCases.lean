import OutputEhRecord

/-! One FDE at offset 32 of `.eh_frame`, which starts 2 bytes into an output section at address 1000. -/
open Aeneas Aeneas.Std Result
open bald_output_eh_record
namespace FrameRenderCases

-- Which foreign types there are, and whether they have parameters, depends on the rest of the workspace.
set_option linter.unusedTactic false in
/-- Nothing here reads a foreign type. -/
instance : Foreign Unit := by
  constructor
  all_goals intros
  all_goals exact Unit

/-- A list as a slice. -/
def slice {T : Type} (l : List T) (h : l.length ≤ 128 := by decide) : Slice T := Slice.from l (by scalar_tac)

/-- Every record has all relocations of its section. A relocation puts the place of its field into the first byte, and each function
starts 7 bytes after the field that has its address. A run of records gets the number of its first page as its first byte, and there are
two threads. Every other call fails. -/
instance : Calls Unit := by
  constructor
  case function0 => exact fun _ x => ok x
  case function1 => exact fun _ x => ok (.from x.val x.property)
  case function5 => exact fun _ _ place _ _ => do
    let pc ← place + 7#u64
    ok (.Ok (pc,false))
  case function15 => exact fun _ _ _ _ writer _ _ base run => do
    let page ← base / 256#usize
    ok (.Ok (),writer,run.set 0#usize (UScalar.cast .U8 page))
  case function16 => exact fun _ cursor _ _ _ => ok ((0#usize,1#usize),cursor)
  case function17 => exact fun _ inst r first _ _ _ out => do
    let (s,r) ← inst.store r first out
    match s with
    | .Ok (.Word _ v) => ok (.Ok (),r,out.set 0#usize (UScalar.cast .U8 v))
    | _ => ok (.Ok (),r,out)
  case function18 => exact fun _ out _ => ok out
  case function33 => exact fun _ _ => ok false
  case function34 => exact ok 0#u32
  case function35 => exact fun _ _ _ addend bias => do lift (core.num.I64.wrapping_add addend bias)
  case function36 => exact fun _ => ok true
  case function38 => exact fun _ rel _ _ place _ => ok (some (.Word rel (UScalar.cast .U32 place)))
  case function39 => exact fun offset record _ _ => do
    let rel ← offset - record
    ok (some (UScalar.cast .Usize rel))
  case function40 => exact fun _ _ => ok (some 0#u32)
  case function43 => exact ok 2#usize
  all_goals intros; exact fail .panic

/-- Every table is empty, every number zero and every condition false. -/
macro "blank" : tactic => `(tactic| repeat' first
  | exact () | exact false | exact 0#u64 | exact 0#u32 | exact 0#u16 | exact 0#u8 | exact 0#usize | exact none
  | exact alloc.vec.Vec.new _ | exact Slice.from [] (by simp) | exact "" | exact Array.repeat _ (0#u64) | exact Array.repeat _ (0#u32)
  | exact Array.repeat _ none | exact id | constructor!)

def cie : bald_layout_script_types.Frag := { (by blank : bald_layout_script_types.Frag) with len := 32#u32 }
def fde : bald_layout_script_types.Frag :=
  { (by blank : bald_layout_script_types.Frag) with in_off := 64#u32, len := 24#u32, out_off := 32#u64, kind := .Fde 0#u32 0x1b#u8 }

def context : FragContext (σ := Unit) :=
  { files := slice []
    layout := { (by blank : EhLayout (σ := Unit)) with
      eh := { (by blank : bald_layout_script_types.EhFrames) with frags := alloc.vec.Vec.from [cie,fde] (by scalar_tac), base := 2#u64 } }
    osec := { (by blank : bald_layout_merge_types.OutputSection (σ := Unit)) with addr := 1000#u64 }
    recording := false }

/-- An FDE whose field at 8 has a relocation of this type for symbol 0. -/
def renderer (kind : Std.U64 := 2#u64) : Renderer (σ := Unit) false false false :=
  { context, frags := slice [cie,fde], collect_fdes := true
    written := ⟨.new _,.new _,.new _⟩
    «section» := some
      { id := fde.section, obj := by blank, bytes := slice (List.replicate 88 0#u8), relas := .Sorted (.from [⟨72#u64,kind,0#i64⟩] (by scalar_tac))
        values := slice [5#u64], symbol_flags := slice [0#u8] }
    cursor := ⟨0#usize,none⟩, last_kind := (0#u32,none) }

/-- The last byte of the place of the field, and the row of the table. -/
def row (kind : Std.U64 := 2#u64) : Option (Nat × List (Nat × Nat)) :=
  match (Renderer.Insts.Bald_eh_frame_runsRenderHalt.render (renderer kind) 1#usize (slice (List.replicate 24 0#u8))).match with
  | .ok (.Ok (),w,out) => some ((out.val.map (·.val)).headD 0,w.written.fdes.val.map fun r => (r.1.val,r.2.val))
  | _ => none

def FrameRenderField : Option (Nat × List (Nat × Nat)) := row
def FrameRenderRow : Option (Nat × List (Nat × Nat)) := row
def FrameRenderPlace : Option (Nat × List (Nat × Nat)) := row
/-- The address itself, in a program at a fixed address. -/
def FrameFieldsFixed : Option (Nat × List (Nat × Nat)) := row 1#u64

/-- Where the record goes and how long it is. -/
def FrameRenderSpan : Option (Nat × Nat) :=
  match (Written.Insts.Bald_eh_frame_runsRecords.span (REWRITTEN := false) ⟨context.layout.eh,slice [cie,fde]⟩ 1#usize).match with
  | .ok (a,b) => some (a.val,b.val)
  | _ => none

/-- 5,000 records of 4 bytes. -/
def many : alloc.vec.Vec bald_layout_script_types.Frag :=
  alloc.vec.Vec.from ((List.range 5000).map fun i => { cie with len := 4#u32, out_off := UScalar.ofNatCore (4*i % 2^64) (Nat.mod_lt _ (by simp)) })
    (by rw [List.length_map,List.length_range]; scalar_tac)

/-- The section before they are written. -/
def old : Slice Std.U8 := Slice.from (List.replicate 20000 9#u8) (by rw [List.length_replicate]; scalar_tac)

/-- Where the run of each thread starts and how long it is. -/
def FrameSplitRow : Option (List (Nat × Nat)) :=
  match (runs.cut ⟨{ context.layout.eh with frags := many },many.deref⟩ old true false).match with
  | .ok (rs,_) => some (rs.val.map fun r => (r.start.val,r.bytes.val.length))
  | _ => none

/-- The first byte of each run in the section. -/
def FrameThreadStart : Option (Nat × Nat) :=
  let c := { context with layout := { context.layout with eh := { context.layout.eh with frags := many, size := 20000#u64 } } }
  match (runs.write_records default c true false old).match with
  | .ok (.Ok _,out) => some ((out.val.map (·.val)).getD 0 0,(out.val.map (·.val)).getD 16384 0)
  | _ => none

/-- Address 5 and addend 7 of the symbol of an ordinary section, in a link that merges the contents of others. -/
def FrameTargetPlain : Option (Nat × Int) :=
  let symbol : bald_elf_abi.Sym := ⟨0#u32,3#u8,0#u8,1#u16,0#u64,0#u64⟩
  let place : bald_layout_placement.Placement := { (by blank : bald_layout_placement.Placement) with offset := 0#u64 }
  let layout : EhLayout (σ := Unit) := { context.layout with placements := slice [slice [place,place]], merge := slice [(by blank)] }
  let object : bald_input_types.ObjectFile (σ := Unit) := { (by blank : bald_input_types.ObjectFile (σ := Unit)) with symbols := slice [symbol] }
  match (EhLayout.section_target layout object ⟨0#u32,0#u32⟩ 5#u64 7#i64).match with
  | .ok (.Ok (v,a)) => some (v.val,a.val)
  | _ => none

end FrameRenderCases
