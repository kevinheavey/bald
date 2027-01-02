import LayoutBinMergeDedup
import LayoutBinMergeNames
import LayoutBinMergeFinish

/-! A small link for `finish_merge_dedup`. Its output already has a section `.r` with ten bytes. Three inputs are merged: the first and the third
are the same strings for `.r`, the second goes to a new section `.s`. There are two shards. -/
open Aeneas Aeneas.Std Result
namespace bald_layout_bin_merge_finish.FinishSample
open bald_layout_merge_types (OutputSectionId OutputSection MergeFrag)
open bald_layout_script_types (OutSecs)

/-- An empty section, or one with `size` bytes. -/
def section_ (n : Slice Std.U8) (size : Std.U64) (flags : Std.U64) : OutputSection := {
  «name» := n, flags, sh_type := 1#u32, script_command := none, align := 1#u64, size, entsize := 0#u64,
  addr := 0#u64, lma := 0#u64, offset := 0#u64, rank := 0#u16, mbind_node := 0#u16, inputs := (), script_name_primary := true,
  backend_metadata := (), script_input_policy := () }

/-- The first section of this name, or a new one at the end. This is `get_sec` for a link without a script, whose names have one class of flags each. -/
def look (out : OutSecs) (n : Slice Std.U8) (flags : Std.U64) (_ : Std.U32) : Result (OutputSectionId × OutSecs) :=
  match out.secs.val.findIdx? (fun s => decide (s.name = n)) with
  | some k => if h : k < 2^32 then ok (⟨BitVec.ofNatLT k h⟩,out) else fail .panic
  | none => if h : out.secs.val.length < 2^32 then do
      let secs ← alloc.vec.Vec.push out.secs (section_ n 0#u64 (flags &&& 2#u64))
      ok (⟨BitVec.ofNatLT out.secs.val.length h⟩,{out with secs})
    else fail .panic

instance : Foreign Unit where
  type0 := Unit
  type1 := Unit

/-- No RISC-V, no script and no errors. All entries have one byte. -/
instance : Calls Unit where
  function0 := fun _ _ _ _ _ => fail .panic
  function1 := fun _ f => ok (.Ok (),f)
  function2 := look
  function3 := look
  function4 := fun _ => ok false
  function5 := fun _ _ => ok (1#u64,48#u64)
  function6 := fun _ => ok none
  function7 := fun _ _ => ok ()
  function8 := fun _ _ _ sections => ok (none,sections)
  function9 := fun _ _ _ _ _ => ok (.Ok ())

def vec {α : Type} (l : List α) (h : l.length ≤ 4 := by decide) : alloc.vec.Vec α := .from l (by scalar_tac)
def slice {α : Type} (l : List α) (h : l.length ≤ 4 := by decide) : Slice α := .from l (by scalar_tac)

def r : Slice Std.U8 := slice [46#u8,114#u8]
def s : Slice Std.U8 := slice [46#u8,115#u8]
/-- The number of an input is stored plus one. -/
def input (k : Std.U32) (some_ : k.val ≠ 0 := by decide) : bald_layout_bin_merge_core.MergeInputId := ⟨⟨k,some_⟩⟩

/-- Of `.r`, the first shard has 5 bytes and the second 7. Of `.s`, only the first has any. It is not loaded, and its table is left for later. -/
def handed : bald_layout_bin_merge_dedup.PreDedupN 3#usize := {
  scanned := vec []
  names := vec [r,s]
  name_meta := vec [⟨50#u64,1#u32,0#u32⟩,⟨48#u64,1#u32,0#u32⟩]
  name_align := vec [4#u64,1#u64]
  sec_ni := vec [0#u32,1#u32,0#u32]
  representatives := vec [input 1#u32,input 2#u32,input 1#u32]
  frag_tables := vec [slice [⟨0#u32,0#u32,5#u32,true,0#u8⟩,⟨5#u32,2#u32,5#u32,true,1#u8⟩],slice []]
  frag_table_of := vec [0#u32,1#u32,0#u32]
  frag_table_sections := vec [input 1#u32,input 2#u32]
  results := vec []
  result_start := vec []
  deferred := vec [false,true]
  shards := vec [⟨vec [5#u64,6#u64],vec [4#u64,1#u64],none⟩,⟨vec [7#u64,0#u64],vec [2#u64,1#u64],none⟩]
  many_merge_frags := false
  compact_merge_radix := false }

def before : OutSecs := { append_descriptions := false, secs := vec [section_ r 10#u64 2#u64], by_name := [], by_command := ⟨[]⟩ }

def context : MergeDedupContext (σ := Unit) := {
  naming := ⟨true,false,false,false,false,false,true⟩, storage := (), files := slice [], gc_sections := false, script := none,
  merge_inputs := vec [⟨0#u32,1#u32⟩,⟨0#u32,2#u32⟩,⟨0#u32,3#u32⟩] }

/-- Sections 1 to 3 of the only file are the three inputs. -/
def places : Slice (Slice bald_layout_placement.Placement) := slice [slice [⟨0#u32,0#u64⟩,⟨2#u32,0#u64⟩,⟨2#u32,1#u64⟩,⟨2#u32,2#u64⟩]]

def finished := finish_merge_dedup 2#usize .alone handed context before places

/-- The names and sizes of the sections, and for each input its section and where its rows are. -/
def shown : Option (List (List Nat × Nat) × List (Nat × Option (List Nat))) :=
  match finished.match with
  | .ok (.Ok (merge,_,_),_,out,_) => some (out.secs.val.map fun s : OutputSection => (s.name.val.map fun b : Std.U8 => b.val,s.size.val),
      merge.maps.val.map fun m : bald_layout_merge_types.FragMap => (m.1.val,m.2.1.map fun rows : Slice MergeFrag => rows.val.map fun f : MergeFrag => f.out_off.val))
  | _ => none
end bald_layout_bin_merge_finish.FinishSample

/-! The merge input of the object in MergeStageExample, two equal constants, through `merge_names`, `dedup_named` and `finish_merge_dedup`. The checker runs this
(`CallsRun` in ShardRegionsCases). -/
namespace bald_layout_bin_merge_finish.Together
open FinishSample (vec slice section_)
open _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_core (DedupScans ScanSec MergeInputId FragStage)

/-- `read_header` isn't translated. It gives the header of the only input. -/
instance names_types : _root_.bald_layout_bin_merge_names.Foreign Unit := ⟨Unit,Unit,Unit⟩

def rodata : Slice Std.U8 := .from [46#u8,114#u8,111#u8,100#u8,97#u8,116#u8,97#u8] (by scalar_tac)
def data : Slice Std.U8 := slice [42#u8,42#u8]
def header : _root_.bald_layout_bin_merge_names.Header := ⟨rodata,⟨18#u64,1#u32,0#u32⟩,1#u64,2#u64,data⟩

instance names_calls : _root_.bald_layout_bin_merge_names.ForeignCalls Unit := ⟨fun _ _ _ _ => ok (.Ok header)⟩

/-- No hash is compared here. -/
instance hashes : _root_.bald_layout_bin_merge_dedup.Foreign Unit :=
  ⟨Slice Std.U8,Unit,fun s => ok (UScalar.cast .U32 (Slice.len s)),fun s => ok s,fun _ => ok 0#u64,fun _ => ok 0#u64⟩

def self : MergeInputId := ⟨⟨1#u32,by decide⟩⟩

def names_in : _root_.bald_layout_bin_merge_names.NameInputs (σ := Unit) := ⟨(),slice [],slice [()],⟨true,false,false,false,false,false,true⟩,slice [self],slice [2#usize]⟩

/-- Both constants go to the first of two shards. -/
def scan : ScanSec 3#usize := ⟨slice [⟨0#u64,1#u64,0#u32⟩,⟨0#u64,1#u64,1#u32⟩],Array.make 3#usize [0#u32,2#u32,2#u32],slice [32#u16,32#u16],slice []⟩
def scans : DedupScans 3#usize := ⟨vec [scan],vec [self],none,false⟩

/-- What the shards write: the first constant stays, at 0, and the second is the same. -/
def workers : bald_par.Par := .mk (fun _ => .whole) (fun k => if k = 0 then 2^32 else 0) fun _ => .alone

def all_ {α β : Type} (f : α → β) (v : alloc.vec.Vec α) : alloc.vec.Vec β := .from (v.val.map f) (by rw [List.length_map]; exact v.slice.property)
def all_slice {α β : Type} (f : α → β) (v : Slice α) : Slice β := .from (v.val.map f) (by rw [List.length_map]; exact v.property)

/-- The same names in the translation of the next function. -/
def names_out (n : _root_.bald_layout_bin_merge_names.MergeNames) : _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_names.MergeNames where
  sec_align := n.sec_align
  merge_data := n.merge_data
  names := n.names
  name_meta := all_ (fun m => ⟨m.flags,m.kind,m.mbind⟩) n.name_meta
  name_align := n.name_align
  representative_frags_by_name := n.representative_frags_by_name
  name_alloc := n.name_alloc
  representative_bytes := n.representative_bytes
  sec_ni := n.sec_ni

/-- The same tables and shards. -/
def dedup_out {n : Std.Usize} (d : _root_.bald_layout_bin_merge_dedup.PreDedupN n) : bald_layout_bin_merge_finish.bald_layout_bin_merge_dedup.PreDedupN n where
  scanned := .new _
  names := d.names
  name_meta := all_ (fun m => ⟨m.flags,m.kind,m.mbind⟩) d.name_meta
  name_align := d.name_align
  sec_ni := d.sec_ni
  representatives := d.representatives
  frag_tables := all_ (all_slice fun r => ⟨r.in_off,r.out_off,r.len,r.owned,r.shard⟩) d.frag_tables
  frag_table_of := d.frag_table_of
  frag_table_sections := d.frag_table_sections
  results := d.results
  result_start := d.result_start
  deferred := d.deferred
  shards := all_ (fun s => ⟨s.sizes,s.aligns,none⟩) d.shards
  many_merge_frags := d.many_merge_frags
  compact_merge_radix := d.compact_merge_radix

/-- The code is there already. -/
def before : bald_layout_script_types.OutSecs := { FinishSample.before with secs := vec [section_ FinishSample.r 1#u64 6#u64] }

def context : MergeDedupContext (σ := Unit) := { FinishSample.context with merge_inputs := vec [⟨0#u32,3#u32⟩] }

/-- Section 3 of the only file is the first merge input. -/
def places : Slice (Slice bald_layout_placement.Placement) := slice [slice [⟨0#u32,0#u64⟩,⟨0#u32,0#u64⟩,⟨4294967294#u32,0#u64⟩,⟨2#u32,0#u64⟩]]

/-- What a call returns if it has no error. -/
def right {α : Type} (r : core.result.Result α anyhow.Error) : Result α := match r with
  | .Ok x => ok x
  | .Err _ => fail .panic

/-- The three calls, one after another. -/
def calls : Result (bald_layout_placement.merge.MergeRows × bald_layout_script_types.OutSecs) := do
  let names ← _root_.bald_layout_bin_merge_names.merge_names .alone names_in.storage names_in.files names_in.merge_inputs names_in.naming names_in.representatives names_in.fragments
  let names ← right names
  let shards ← _root_.bald_layout_bin_merge_dedup.dedup_named 2#usize workers () scans (names_out names)
  let shards ← right shards
  let finished ← finish_merge_dedup 2#usize .alone (dedup_out shards) context before places
  let merge ← right finished.1
  ok (merge.1,finished.2.2.1)

/-! ## The route of a giant link -/

/-- Bald takes this route from 65536 strings or constants on, so `merge_names` is told of that many. The section has two. -/
def many_in : _root_.bald_layout_bin_merge_names.NameInputs (σ := Unit) := { names_in with fragments := slice [65536#usize] }

def section_none : _root_.bald_layout_bin_merge_dedup.bald_elf_abi.Shdr := ⟨0#u32,0#u32,0#u64,0#u64,0#u64,0#u64,0#u32,0#u32,0#u64,0#u64⟩

/-- The file, with the section's two constants. -/
def object : _root_.bald_layout_bin_merge_dedup.bald_input_types.ObjectFile (σ := Unit) := {
  «name» := toStr "a", cache_record := none, data := data, e_machine := 62#u16, elf32 := false, big_endian := false, e_flags := 0#u32,
  origin := (), name_flags := (), section_features := (), common_storage := none, has_deplibs := false, attributes_section := none,
  sections := slice [section_none,section_none,section_none,⟨0#u32,1#u32,18#u64,0#u64,0#u64,2#u64,0#u32,0#u32,1#u64,1#u64⟩], shstrtab := slice [], symbols := slice [], strtab := slice [], shndx_ext := slice [],
  first_global := 0#usize, local_frames := none, relas := (), lazy_relas := slice [], storage := (), alloc_rela_count := 0#usize, comdat_groups := slice [], comdat_order := slice [], comdat_offsets := Array.repeat 17#usize 0#u32,
  comdat_bytes := slice [], gsym_meta := slice [], sec_name_lens := slice [], sec_class := slice [], copied_bytes := 0#u64, section_sizes := (), merge_bytes := 0#u64, versioned_globals := false,
  symbol_features := (), has_merge_symbol := false, may_have_link_order := false, unknown_alloc_type := false, nonalloc_relocations := false, link_order_sections := slice [], version_codes := slice [],
  place_hints := slice [], decompressed := none }

def taken : Slice _root_.bald_layout_bin_merge_dedup.bald_input_types.InputSectionId := slice [⟨0#u32,3#u32⟩]

/-- What the first shard writes: both constants lead to one place, and the first is its owner. -/
def rows_left : bald_par.Par := .mk (fun _ => .whole) (fun k => ([0,0,1,1,0, 1,0,1,0,0] : List Nat).getD k 0) fun _ => .alone

/-- The value, if there is one. -/
def there {α : Type} : Option α → Result α
  | some x => ok x
  | none => fail .panic

/-- The same with `scan` and `dedup_grouped`. -/
def grouped_calls : Result (bald_layout_placement.merge.MergeRows × bald_layout_script_types.OutSecs) := do
  let names ← _root_.bald_layout_bin_merge_names.merge_names .alone many_in.storage many_in.files many_in.merge_inputs many_in.naming many_in.representatives many_in.fragments
  let names ← right names
  let groups ← _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_grouped.scan .alone (slice [object]) taken
  let groups ← right groups
  let groups ← there groups
  let shards ← _root_.bald_layout_bin_merge_dedup.dedup_grouped rows_left () groups (names_out names) (vec [self])
  let shards ← there shards
  let finished ← finish_merge_dedup 32#usize .alone (dedup_out shards) context before places
  let merge ← right finished.1
  ok (merge.1,finished.2.2.1)

/-- What such calls leave: the sizes of the sections, and for each input its section and where its rows are. -/
def result (r : Result (bald_layout_placement.merge.MergeRows × bald_layout_script_types.OutSecs)) : Option (List Nat × List (Nat × Option (List Nat))) :=
  match r.match with
  | .ok (merge,out) => some (out.secs.val.map fun s => s.size.val,merge.maps.val.map fun m : bald_layout_merge_types.FragMap =>
      (m.1.val,m.2.1.map fun rows : Slice bald_layout_merge_types.MergeFrag => rows.val.map fun f : bald_layout_merge_types.MergeFrag => f.out_off.val))
  | _ => none

def shown := result calls
def grouped_shown := result grouped_calls

end bald_layout_bin_merge_finish.Together

/-! Two files with merged sections: section 1 of the first, which has a section 2 of another class, and sections 1 and 3 of the second. -/
namespace bald_layout_bin_merge_finish.Two
open FinishSample (vec slice)

def naming : bald_layout_bin_names.OrphanNaming := ⟨true,false,false,false,false,false,true⟩
def file (words : Slice Std.U32) : bald_layout_bin_classify.PreFile := ⟨.Packed words,false,.new _,.new _,.new _,.new _,naming,none⟩
def pre : bald_layout_bin_classify.PreClass := ⟨naming,vec [file (slice [508#u32,512#u32]),file (slice [508#u32,1020#u32])]⟩

/-- The merge inputs of these files. The checker runs this (`InputsCollected` in ShardRegionsCases). -/
def shown : Option (List (Nat × Nat)) :=
  match (bald_layout_bin_merge_dedup.collect_merge_inputs .alone pre none).match with
  | .ok v => some (v.val.map fun x : bald_input_types.InputSectionId => (UScalar.val x.file,UScalar.val x.section))
  | _ => none
end bald_layout_bin_merge_finish.Two
