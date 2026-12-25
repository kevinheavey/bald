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
  function10 := fun _ _ _ _ _ _ => fail .panic

def vec {α : Type} (l : List α) (h : l.length ≤ 4 := by decide) : alloc.vec.Vec α := .from l (by scalar_tac)
def slice {α : Type} (l : List α) (h : l.length ≤ 4 := by decide) : Slice α := .from l (by scalar_tac)

def r : Slice Std.U8 := slice [46#u8,114#u8]
def s : Slice Std.U8 := slice [46#u8,115#u8]
/-- The number of an input is stored plus one. -/
def input (k : Std.U32) (some_ : k.val ≠ 0 := by decide) : bald_layout_bin_merge_core.MergeInputId := ⟨⟨k,some_⟩⟩

/-- Of `.r`, the first shard has 5 bytes and the second 7. Of `.s`, only the first has any. -/
def handed : bald_layout_bin_merge_dedup.PreDedupN 3#usize := {
  scanned := vec []
  names := vec [r,s]
  name_meta := vec [⟨50#u64,1#u32,0#u32⟩,⟨50#u64,1#u32,0#u32⟩]
  name_align := vec [4#u64,1#u64]
  sec_ni := vec [0#u32,1#u32,0#u32]
  representatives := vec [input 1#u32,input 2#u32,input 1#u32]
  frag_tables := vec [slice [⟨0#u32,0#u32,5#u32,true,0#u8⟩,⟨5#u32,2#u32,5#u32,true,1#u8⟩],slice [⟨0#u32,3#u32,3#u32,true,0#u8⟩]]
  frag_table_of := vec [0#u32,1#u32,0#u32]
  frag_table_sections := vec [input 1#u32,input 2#u32]
  results := vec []
  result_start := vec []
  deferred := vec [false,false]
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
  | .ok (.Ok (merge,_,_),_,_,out) => some (out.secs.val.map fun s : OutputSection => (s.name.val.map fun b : Std.U8 => b.val,s.size.val),
      merge.maps.val.map fun m : bald_layout_merge_types.FragMap => (m.1.val,m.2.1.map fun rows : Slice MergeFrag => rows.val.map fun f : MergeFrag => f.out_off.val))
  | _ => none
end bald_layout_bin_merge_finish.FinishSample
