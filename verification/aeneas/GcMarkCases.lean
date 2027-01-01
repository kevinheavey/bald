import GcMark

/-! One worker, one mark and one pass over unwind records. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure
open bald_input_types (InputSectionId)
namespace GcMarkCases

/-! One section leads to a hundred, which lead to nothing. -/

private abbrev Log := List Nat

private def find (log : Log) (batch : Slice InputSectionId) : alloc.vec.Vec InputSectionId × Log :=
  (.from (if log.isEmpty then List.replicate 100 ⟨0#u32,0#u32⟩ else [])
    (by split <;> simp; scalar_tac),log ++ [batch.val.length])

private def expand : core.ops.function.FnMut Log (Slice InputSectionId × alloc.vec.Vec InputSectionId)
    (alloc.vec.Vec InputSectionId) where
  FnOnceInst := { call_once := fun log args => ok (find log args.1).1 }
  call_mut := fun log args => ok (find log args.1)

private def spawn : core.ops.function.FnMut Log (alloc.vec.Vec InputSectionId) Unit where
  FnOnceInst := { call_once := fun _ _ => ok () }
  call_mut := fun log batch => ok ((),log ++ [batch.val.length])

/-- The lengths of the expanded and of the spawned batches. -/
def BatchLengths : Option (Log × Log) :=
  match (chase expand spawn (.from [⟨0#u32,0#u32⟩] (by simp; scalar_tac)) [] []).match with
  | .ok out => some out
  | _ => none

/-! Section 65 is in the second word. Its read-modify-write finds every bit but the one it sets. -/

private def live : bald_gc_state.Live where
  base := .from [0#u32,70#u32] (by simp; scalar_tac)
  bits := .from [(0#u64,id),(0#u64,fun bits => ~~~bits)] (by simp; scalar_tac)
  parents := .from [] (by simp)

def MarkBit : Option Bool :=
  match (bald_gc_state.Live.mark live ⟨0#u32,65#u32⟩).match with
  | .ok out => some out
  | _ => none

/-! One record says that section 1 keeps section 2, and another that 3 keeps 4. -/

private def marks : bald_gc_unwind.Marks (List Nat) where
  live := fun m a => ok (m.contains a.section.val)
  mark := fun m _ b => ok (!m.contains b.section.val,if m.contains b.section.val then m else m ++ [b.section.val])
  expand := fun m _ found => ok (m,found)

private def group : bald_gc_unwind.ArmedFdeGroup :=
  ⟨.from [⟨⟨0#u32,1#u32⟩,0#u32,1#u32⟩,⟨⟨0#u32,3#u32⟩,1#u32,1#u32⟩] (by simp; scalar_tac),
    .from [⟨0#u32,2#u32⟩,⟨0#u32,4#u32⟩] (by simp; scalar_tac)⟩

/-- Whether a pass reports a change, and the live sections after it. -/
def pass (live : List Nat) : Option (Bool × List Nat) :=
  match (bald_gc_unwind.expand_live_dependents marks group live).match with
  | .ok ((_,changed),m) => some (changed,m)
  | _ => none

def RES7 := pass [1]
def RES7.dead := pass [3]

/-! Section 1 leads to section 2 of its file, by a symbol to section 5 of file 1, and by another
symbol nowhere. Its group goes on with section 3. Section 2 leads to section 0. -/

private def graph : GcGraphView where
  files := .from [⟨.from [2#u32,2147483648#u32,2147483649#u32,0#u32] (by simp; scalar_tac),
    .from [0#u32,0#u32,3#u32,4#u32,4#u32] (by simp; scalar_tac),.new _⟩] (by simp; scalar_tac)
  targets := .from [.from [(4294967302#u64 : Std.U64),0#u64] (by simp; scalar_tac)] (by simp; scalar_tac)
  rings := .from [(.from [4294967295#u32,3#u32,4294967295#u32,1#u32] (by simp; scalar_tac) : alloc.vec.Vec Std.U32)] (by simp; scalar_tac)

/-- No section is live yet, and the link records what marks each one. -/
private def unmarked : bald_gc_state.Live where
  base := .from [0#u32,4#u32,10#u32] (by simp; scalar_tac)
  bits := .from [(0#u64,fun _ => 0#u64)] (by simp; scalar_tac)
  parents := .from (List.replicate 10 (0#u32,fun x => x)) (by simp; scalar_tac)

private def numbers (found : alloc.vec.Vec InputSectionId) : List (Nat × Nat) := found.val.map fun s => (s.file.val,s.section.val)

def ExpandedBatch : Option (List (Nat × Nat)) :=
  match (expand_batch graph unmarked (.from [⟨0#u32,1#u32⟩,⟨0#u32,2#u32⟩] (by simp; scalar_tac)) (.from [] (by simp))).match with
  | .ok found => some (numbers found)
  | _ => none

def ExpandedSection : Option (List (Nat × Nat)) :=
  match (expand_pre graph unmarked ⟨0#u32,1#u32⟩ (.from [] (by simp))).match with
  | .ok found => some (numbers found)
  | _ => none
def GroupMember := ExpandedSection

/-- A section through its packed word and back. -/
def PackedTarget : Option (Option (Nat × Nat)) :=
  match (do GcTarget.section (← GcTarget.resolved ⟨7#u32,4294967295#u32⟩)).match with
  | .ok found => some (found.map fun s => (s.file.val,s.section.val))
  | _ => none

/-- Symbols 3, 5 and 64 have slots. The table of counts, and the edges to section 7 and to symbols 5 and 64. -/
def DenseSlots : Option (List Nat × List Nat) :=
  match (bald_gc_pre.rank_and_renumber_inner (.from [40#u64,1#u64] (by simp; scalar_tac)) (.from [0#u32,0#u32,0#u32] (by simp; scalar_tac))
    (.from [7#u32,2147483653#u32,2147483712#u32] (by simp; scalar_tac))).match with
  | .ok (rank,edges) => some (rank.val.map (·.val),edges.val.map fun e => (show Std.U32 from e).val)
  | _ => none

/-- Sections 1 to 3 of four can go, and only 2 has a mark. The counts, and the table that lists what goes. -/
def SweptSections : Option ((Nat × Nat) × Option (List Bool)) :=
  match (bald_gc_state.sweep_file ⟨.from [0#u32,4#u32] (by simp; scalar_tac),.from [(4#u64,id)] (by simp; scalar_tac),.from [] (by simp)⟩
    0#u32 4#usize (.from [14#u64] (by simp; scalar_tac)) none).match with
  | .ok ((total,swept),table) => some ((total.val,swept.val),table.map (·.val))
  | _ => none

/-! A file with four symbols: undefined, in section 3, in section 70000 and global. -/

instance : Foreign Unit := ⟨Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit⟩

/-- A CIE at 0, an FDE at 12 and a terminator. -/
private def frameBytes : Slice Std.U8 :=
  let bytes := [8,0,0,0, 0,0,0,0, 0,0,0,0, 12,0,0,0, 16,0,0,0, 0,0,0,0, 0,0,0,0, 0,0,0,0].map fun n : Nat => UScalar.ofNatCore (ty := .U8) (n % 2^8) (Nat.mod_lt _ (by decide))
  .from bytes (by simp [bytes]; scalar_tac)

/-- Section 0 refers to symbols 1 and 3. Section 1 holds `frameBytes`, whose CIE refers to symbol 2 and whose FDE to symbol 3, but
its table is in the wrong order: the sort turns a table around. The cache of targets is always empty. -/
instance : Calls Unit where
  function0 := by intros; exact fail .undef -- size_of
  function1 _ := ok 1#usize -- align_of
  function2 _ := ok true -- needs_drop
  function3 := by intros; exact fail .undef -- fmt
  function4 := by intros; exact fail .undef -- fmt
  function5 b := ok (b,id) -- new
  function6 _ := ok false -- into_inner
  function7 _ _ _ := ok () -- store
  function8 := by intros; exact fail .undef -- ext_context
  function9 := by intros; exact fail .undef -- ext_context
  function10 := by intros; exact fail .undef -- decode_for
  function11 := by intros; exact fail .undef -- get
  function12 _ _ _ _ := ok (.new _) -- drain_pre, which empties the worklist
  function13 _ _ _ fdes := if fdes.groups.val.length = 0 then fail .panic else ok () -- fde_fixpoint
  function14 _ _ := ok none
  function15 _ _ _ := ok ()
  function16 := by intros; exact ok (.new _) -- cast_slice
  function17 := ok false -- has_popcnt
  function18 _ := ok false -- LinkStorage.lld_input_validation
  function19 := by intros; exact fail .undef -- section_name
  function20 := ok
  function21 _ _ _ _ := ok (.Ok ())
  function22 _ t _ := ok (t,(0#u32,0#u64))
  function23 _ := ok true
  function24 := ok 2#usize -- current_num_threads
  function25 _ i := ok (.Ok (.Full (if i = 0#usize then .from [⟨0#u64,4294967297#u64,0#i64⟩,⟨8#u64,12884901889#u64,0#i64⟩] (by simp; scalar_tac)
    else .from [⟨20#u64,12884901889#u64,0#i64⟩,⟨8#u64,8589934593#u64,0#i64⟩] (by simp; scalar_tac))))
  function26 t v := match t with
    | .Full rows => ok (.Full (.from rows.val.reverse (by simp)),v)
    | t => ok (t,v)
  function27 _ _ _ _ := ok none -- frame_run
  function28 _ _ := ok (.Ok frameBytes)
  function29 s _ := ok s
  function30 _ _ _ _ := ok () -- record_gcpre
  function31 _ _ := ok none -- gcpre
  function32 _ := ok () -- read

private def symbol (section_ : Std.U16) : bald_elf_abi.Sym := ⟨0#u32,0#u8,0#u8,section_,0#u64,0#u64⟩

private def file : bald_input_types.ObjectFile :=
  ⟨toStr "",none,.new _,62#u16,false,false,0#u32,(),0#u8,0#u16,none,false,none,.new _,.new _,
    .from [symbol 0#u16,symbol 3#u16,symbol 65535#u16,symbol 3#u16] (by simp; scalar_tac),.new _,
    .from [0#u32,0#u32,70000#u32,0#u32] (by simp; scalar_tac),3#usize,none,(),.new _,(),0#usize,.new _,.new _,
    Array.repeat 17#usize 0#u32,.new _,.new _,.new _,.new _,0#u64,(),0#u64,false,(),false,false,false,false,.new _,.new _,.new _,none⟩

/-- The edge of a relocation against each symbol, and against one past the end. -/
def SymbolEdges : Option (List (Option Nat)) :=
  [0#u32,1#u32,2#u32,3#u32,4#u32].mapM fun s => match (bald_gc_section_scan.symbol_edge file s).match with
    | .ok e => some (e.map (UScalar.val (ty := .U32)))
    | _ => none

/-! Edges 0 and 34 share a place in the table. -/

private def filtered : List Std.U32 → bald_gc_section_scan.EdgeFilter → Result (List Bool)
  | [],_ => ok []
  | e :: es,f => do
    let (new,f) ← bald_gc_section_scan.EdgeFilter.insert f e
    let rest ← filtered es f
    ok (new :: rest)

/-- Whether the filter passes on each edge. -/
def CollidingEdges : Option (List Bool) :=
  match (bald_gc_section_scan.EdgeFilter.new 6#usize >>= filtered [0#u32,0#u32,1#u32,34#u32,0#u32]).match with
  | .ok out => some out
  | _ => none

/-! A list as a sink. It keeps edges and drops the rest. -/

private def list : bald_gc_section_scan.Sink (List Nat) :=
  ⟨fun s => ok s,fun s e => ok (s ++ [UScalar.val (ty := .U32) e]),fun s _ => ok s,fun s _ => ok s,fun s _ => ok s,fun s _ => ok s,fun s _ => ok s,
    fun s _ => ok s⟩

private def plain : bald_gc_section_scan.Row bald_elf_abi.Rela := ⟨⟨⟨fun r => ok r,fun _ r => ok r⟩⟩,fun r => ok r⟩

private def frameWords : bald_gc_section_scan.Sink (List Nat) := {list with
    edge := fun s _ => ok s, fde := fun s w => ok (s ++ [w.val]), fdes := fun s ws => ok (s ++ ws.val.map (·.val))}

/-- The words for an FDE with relocations 1 to 3 of four, against symbols 3, 1 and 2, whose CIE names symbol 9. -/
def FrameWords : Option (List Nat) :=
  let row (symbol : Nat) (h : symbol * 2^32 < 2^64) : bald_elf_abi.Rela := ⟨0#u64,UScalar.ofNatCore (symbol * 2^32) h,0#i64⟩
  let rows := [row 7 (by decide),row 3 (by decide),row 1 (by decide),row 2 (by decide)]
  match (bald_gc_section_scan.scan_fde plain frameWords file
      (.from rows (by simp [rows]; scalar_tac)) 1#usize 4#usize (.from [9#u32] (by simp; scalar_tac)) []).match with
  | .ok out => some out
  | _ => none

/-- The last local and first global, each the only relocation of its FDE, with no CIE dependencies. -/
def FramePCs : Option (List (List Nat)) :=
  let rows : List bald_elf_abi.Rela := [⟨8#u64,8589934593#u64,0#i64⟩,⟨20#u64,12884901889#u64,0#i64⟩]
  rows.mapM fun row => match (bald_gc_section_scan.scan_fde plain frameWords file
      (.from [row] (by simp; scalar_tac)) 0#usize 1#usize (.from [] (by simp)) []).match with
    | .ok out => some out
    | _ => none

/-- An unrelocated CIE and one PC at byte 16. The first global still needs a word. -/
def LocalFramePC : Option (List (Option (Nat × Nat))) :=
  let bytes := [4,0,0,0, 0,0,0,0, 8,0,0,0, 12,0,0,0, 0,0,0,0].map fun n : Nat =>
    UScalar.ofNatCore (ty := .U8) (n % 2^8) (Nat.mod_lt _ (by decide))
  let rows : List bald_elf_abi.Rela := [⟨16#u64,8589934593#u64,0#i64⟩,⟨16#u64,12884901889#u64,0#i64⟩]
  rows.mapM fun row => match (bald_gc_section_scan.local_pc_run plain ⟨.from bytes (by simp [bytes]; scalar_tac),0#usize,false,false⟩
      (.from [row] (by simp; scalar_tac)) file.first_global).match with
    | .ok out => some (out.map fun p => (p.1.val,p.2.val))
    | _ => none

/-- The symbols of the CIEs at 0, 24 and 60, and of an offset without one. -/
def CieRuns : Option (List (Nat × Nat)) :=
  let p : bald_gc_section_scan.Personalities :=
    ⟨.from [(0#usize,0#u32),(24#usize,2#u32),(60#usize,3#u32)] (by simp; scalar_tac),.from [5#u32,6#u32,7#u32,8#u32] (by simp; scalar_tac)⟩
  [0#usize,24#usize,60#usize,30#usize].mapM fun cie => match (bald_gc_section_scan.Personalities.range p cie).match with
    | .ok (a,b) => some (a.val,b.val)
    | _ => none

/-- Relocations of type 0 against symbol 1 and of type 1 against symbols 2, 2 and 3. -/
def ScannedRows : Option (List Nat) :=
  let row (symbol kind : Nat) (h : symbol * 2^32 + kind < 2^64) : bald_elf_abi.Rela := ⟨0#u64,UScalar.ofNatCore (symbol * 2^32 + kind) h,0#i64⟩
  let rows := [row 1 0 (by decide),row 2 1 (by decide),row 2 1 (by decide),row 3 1 (by decide)]
  match (bald_gc_section_scan.scan_rows plain list file (.from rows (by simp [rows]; scalar_tac)) []).match with
  | .ok out => some out.2
  | _ => none

/-- Every global symbol is its own global, defined by symbol 3 of file 0. -/
private def symbols : targets.Definitions Unit :=
  ⟨fun _ _ s => ok (some s),fun _ _ => ok (.Section ⟨0#u32,3#u32⟩)⟩

/-- The targets of symbol 3 and of number 200, which the file does not have. -/
def TargetRows : Option (List Nat) :=
  match (targets.file_targets symbols (.from [file] (by simp; scalar_tac)) 0#u32 (.from [8#u64,0#u64,0#u64,256#u64] (by simp; scalar_tac))
      () (.new _) (.new _) (.from [0#u64,0#u64] (by simp; scalar_tac))).match with
  | .ok out => some (out.val.map (UScalar.val (ty := .U64)))
  | _ => none

/-- The words for a CIE at 0 that names symbol 2, an FDE at 12 against symbol 3, and a terminator. -/
def FrameRecords : Option (List Nat) :=
  let rows : List bald_elf_abi.Rela := [⟨8#u64,8589934593#u64,0#i64⟩,⟨20#u64,12884901889#u64,0#i64⟩]
  match (bald_gc_section_scan.scan_records plain frameWords file 5#usize ⟨frameBytes,0#usize,false,false⟩
      (.from rows (by simp [rows]; scalar_tac)) []).match with
  | .ok out => some out
  | _ => none

/-- The file with these two sections. -/
private def scanned : bald_input_types.ObjectFile :=
  let header : bald_elf_abi.Shdr := ⟨0#u32,1#u32,2#u64,0#u64,0#u64,32#u64,0#u32,0#u32,1#u64,0#u64⟩
  {file with
    sections := .from [header,header] (by simp; scalar_tac), sec_class := .from [(49#u8 : Std.U8),81#u8] (by simp; scalar_tac)}

/-- A whole section, with a mark in the log for each call: 1000 for a global, 2000 for a section that GC can collect, 3000 for a pin and
4000 for a personality. The classes are those of an allocated section that GC keeps and of .eh_frame. -/
private def whole (section_ : Std.Usize) : Option (List Nat) :=
  let log : bald_gc_section_scan.Sink (List Nat) := ⟨fun s => ok s,fun s e => ok (s ++ [UScalar.val (ty := .U32) e]),fun s n => ok (s ++ [1000 + n.val]),
    fun s n => ok (s ++ [2000 + n.val]),fun s n => ok (s ++ [3000 + n.val]),fun s w => ok (s ++ [w.val]),
    fun s ws => ok (s ++ ws.val.map (·.val)),fun s n => ok (s ++ [4000 + n.val])⟩
  match (bald_gc_section_scan.scan_section log scanned section_ []).match with
  | .ok (.Ok (),out) => some out
  | _ => none

def PinnedSection := whole 0#usize
def FrameSection := whole 1#usize

/-- A chunk of both sections: where the edges of each start, the edges, and the words. -/
def ScannedChunk : Option (List Nat × List Nat × List Nat) :=
  match (bald_gc_section_scan.scan_chunk scanned ⟨0#usize,2#usize⟩).match with
  | .ok (.Ok c) => some (c.starts.val.map (·.val),c.edges.val.map (UScalar.val (ty := .U32)),c.fdes.val.map (·.val))
  | _ => none

/-- The records 1 with 2, 3 with 2 and 9, and 9 with 1, if symbol 9 has no section and each other one is in the section with its number. -/
def ArmedGroup : Option (List (Nat × Nat × Nat) × List Nat) :=
  let look (_ : Unit) (s : bald_input_types.SymbolId) : Result (Option InputSectionId) := ok (if s = 9#u32 then none else some ⟨0#u32,s⟩)
  let call : core.ops.function.Fn Unit bald_input_types.SymbolId (Option InputSectionId) :=
    ⟨⟨⟨look⟩,fun u s => do let o ← look u s; ok (o,u)⟩,look⟩
  match (bald_gc_unwind.arm_records call (.new _) ⟨.from [1#u32,1#u32,2#u32,3#u32,2#u32,2#u32,9#u32,9#u32,1#u32,1#u32] (by simp; scalar_tac)⟩ ()).match with
  | .ok g => some (g.fdes.val.map fun f => (f.func.section.val,f.lsda_start.val,f.lsda_len.val),g.lsdas.val.map (·.section.val))
  | _ => none

/-- The one group of the records 1 without names and 3 with 4. -/
def CutRecords : Option (List (Nat × Nat)) :=
  match (bald_gc_pre.record_groups 0#u32 (.from [1#u32,0#u32,3#u32,1#u32,4#u32] (by simp; scalar_tac))).match with
  | .ok gs => some (gs.val.map fun g => (UScalar.val (ty := .U32) g.start,UScalar.val (ty := .U32) g.end))
  | _ => none

/-- Where each symbol of the file leads, and one past the end. The table has section 5 of file 0 for the global. -/
def RecordTargets : Option (List (Option (Nat × Nat))) :=
  [0#u32,1#u32,2#u32,3#u32,4#u32].mapM fun s => match (targets.record_target file 7#u32
      (.from [8#u64] (by simp; scalar_tac),.from [0#u32,1#u32] (by simp; scalar_tac)) (.from [(6#u64 : Std.U64)] (by simp; scalar_tac)) s).match with
    | .ok o => some (o.map fun s => (s.file.val,s.section.val))
    | _ => none

/-- The same for where the rows start. -/
def ScannedChunk.starts := ScannedChunk

/-- The records of symbol 3, which the file leaves undefined, of 4, which it defines, and of 0, which is its own. -/
def UndefinedFunctions : Option (List Nat) :=
  let look (_ : Unit) (s : bald_input_types.SymbolId) : Result (Option InputSectionId) := ok (some ⟨0#u32,s⟩)
  let call : core.ops.function.Fn Unit bald_input_types.SymbolId (Option InputSectionId) :=
    ⟨⟨⟨look⟩,fun u s => do let o ← look u s; ok (o,u)⟩,look⟩
  let object := {file with symbols := .from [symbol 0#u16,symbol 3#u16,symbol 3#u16,symbol 0#u16,symbol 1#u16] (by simp; scalar_tac)}
  match (bald_gc_unwind.roots.undefined_functions call object ⟨.from [3#u32,1#u32,1#u32,4#u32,0#u32,0#u32,0#u32] (by simp; scalar_tac)⟩ ()).match with
  | .ok found => some (found.val.map (·.section.val))
  | _ => none

/-- The section of a default, a hidden and a protected definition in section 1, and of one in section 3, which the file does not have. -/
def ExportedSections : Option (List (Option Nat)) :=
  let object := {scanned with symbols := .from [symbol 0#u16,symbol 1#u16,symbol 3#u16] (by simp; scalar_tac)}
  [(0#u8,1#u32),(2#u8,1#u32),(3#u8,1#u32),(0#u8,2#u32)].mapM fun (visibility,s) =>
    match (bald_gc_state.exported_section (.from [object] (by simp; scalar_tac))
      ⟨(),0#u32,.Section ⟨0#u32,s⟩,0#u8,0#u8,visibility,0#u8,.None,false,false,0#u8⟩).match with
    | .ok o => some (o.map (·.section.val))
    | _ => none

/-- Tables with room for more than the two sections have. -/
private def emptyTables : bald_gc_pre.Writers :=
  ⟨⟨.from [9#u32,9#u32,9#u32] (by simp; scalar_tac),0#usize⟩,⟨.from [(9#u32 : Std.U32),9#u32,9#u32] (by simp; scalar_tac),0#usize⟩,
    ⟨.from [0#u64] (by simp; scalar_tac),4#usize⟩,⟨.from [0#u64] (by simp; scalar_tac),2#usize⟩,.new _,.new _,.new _⟩

private def shown (w : bald_gc_pre.Writers) : List Nat × List Nat × List Nat × List Nat :=
  (w.offsets.offsets.val.map (·.val),w.edges.edges.val.map (UScalar.val (ty := .U32)),
    [w.referenced.words,w.collectable.words].flatMap fun b => b.val.map (·.val),w.fdes.val.map (·.val))

/-- The serial scan of both sections into tables with room for them: where the edges start, the edges, the bits and the words. -/
def SerialScan : Option (List Nat × List Nat × List Nat × List Nat) :=
  let sink : bald_gc_section_scan.Sink bald_gc_pre.Writers := open bald_gc_pre.Writers.Insts.Bald_gc_section_scanSink in
    ⟨fun w => do let (w,_) ← begin w; ok w,fun w e => do let (w,_) ← edge w e; ok w,fun w n => do let (w,_) ← referenced w n; ok w,
      fun w n => do let (w,_) ← collectable w n; ok w,fun w n => do let (w,_) ← pin w n; ok w,fun w n => do let (w,_) ← fde w n; ok w,
      fun w n => do let (w,_) ← fdes w n; ok w,fun w n => do let (w,_) ← personality w n; ok w⟩
  match (bald_gc_section_scan.scan_sections sink scanned ⟨0#usize,2#usize⟩ emptyTables).match with
  | .ok (.Ok _,w) => some (shown w)
  | _ => none

/-- The same from a chunk for each section. -/
def ParallelScan : Option (List Nat × List Nat × List Nat × List Nat) :=
  let chunk (start stop : Std.Usize) (w : bald_gc_pre.Writers) : Result bald_gc_pre.Writers := do
    let made ← bald_gc_section_scan.scan_chunk scanned ⟨start,stop⟩
    match made with
    | .Ok c => do let (w,_) ← bald_gc_pre.replay c w; ok w
    | .Err _ => fail .panic
  match (do let w ← chunk 0#usize 1#usize emptyTables; chunk 1#usize 2#usize w).match with
  | .ok w => some (shown w)
  | _ => none

/-- The roots of two names: section 1 defines the first, and the second is a marker of sections 2 and 3. -/
def NamedSections : Option (List Nat) :=
  let link : bald_gc_unwind.roots.Named Unit := ⟨fun _ n => ok (if n.val.length = 1 then some ⟨0#u32,1#u32⟩ else none),
    fun _ n => ok (if n.val.length = 1 then .new _ else .from [⟨0#u32,2#u32⟩,⟨0#u32,3#u32⟩] (by simp; scalar_tac))⟩
  match (bald_gc_unwind.roots.named_roots link (.from [.from [97#u8] (by simp; scalar_tac),.from [98#u8,98#u8] (by simp; scalar_tac)]
      (by simp; scalar_tac)) () (.new _)).match with
  | .ok w => some (w.val.map (·.section.val))
  | _ => none

/-- Section 1 refers to the second name, of sections 5 and 6, and section 2 to the first one, of section 4. -/
def MarkerRecords : Option (List (Nat × Nat × Nat) × List Nat) :=
  match (bald_gc_unwind.marker_group (.from [.from [⟨0#u32,4#u32⟩] (by simp; scalar_tac),.from [⟨0#u32,5#u32⟩,⟨0#u32,6#u32⟩] (by simp; scalar_tac)]
      (by simp; scalar_tac)) (.from [(⟨0#u32,1#u32⟩,1#u32),(⟨0#u32,2#u32⟩,0#u32)] (by simp; scalar_tac))).match with
  | .ok g => some (g.fdes.val.map fun f => (f.func.section.val,f.lsda_start.val,f.lsda_len.val),g.lsdas.val.map (·.section.val))
  | _ => none

/-- Symbols 1 and 67, of which 67 is global 40, the marker of name 7. Its bit is the first of the second word. -/
def MarkedRows : Option (List Nat) :=
  match (bald_gc_pre.markers.marked_ranks ⟨.from [(40#u32,7#u32)] (by simp; scalar_tac),1099511627776#u64⟩
      (.from [2#u64,8#u64] (by simp; scalar_tac)) (.from [5#u32,6#u32] (by simp; scalar_tac)) 64#usize
      (.from [9#u32,9#u32,9#u32,40#u32] (by simp; scalar_tac)) 0#usize 2#usize).match with
  | .ok out => some (out.val.flatMap fun r => [r.1.val,r.2.val])
  | _ => none

/-- The same, for the rank at the start of the second word. -/
def MarkedRows.word := MarkedRows

/-- Section 0 refers to section 6 and section 1 to dense index 6, which stands for the marker of name 7. -/
def MarkerSections : Option (List Nat) :=
  match (bald_gc_pre.markers.referring_sections (.from [(6#u32 : Std.U32),2147483654#u32] (by simp; scalar_tac))
      (.from [0#u32,1#u32,2#u32] (by simp; scalar_tac)) (.from [(0#usize,6#u32,7#u32)] (by simp; scalar_tac)) 0#usize 2#usize).match with
  | .ok out => some (out.val.flatMap fun r => [r.1.val,r.2.val])
  | _ => none

/-- What a terminator at 0 notes: the edge of symbol 1 at 3, but not that of symbol 3 at 4. The pin comes last. -/
def TerminatorEdges : Option (List Nat) :=
  let pins : bald_gc_section_scan.Sink (List Nat) := {list with pin := fun s w => ok (s ++ [w.val])}
  match (bald_gc_section_scan.terminator_edges plain pins file 5#usize 0#usize
      (.from [⟨3#u64,4294967297#u64,0#i64⟩,⟨4#u64,12884901889#u64,0#i64⟩] (by simp; scalar_tac)) 0#usize []).match with
  | .ok out => some out
  | _ => none

/-- Section 1 is on the list and keeps section 2, which keeps section 3. Both ranges can be shared. -/
def Chased : Option (List Nat) :=
  let group : bald_gc_unwind.ArmedFdeGroup :=
    ⟨.from [⟨⟨0#u32,1#u32⟩,0#u32,1#u32⟩,⟨⟨0#u32,2#u32⟩,1#u32,1#u32⟩] (by simp; scalar_tac),.from [⟨0#u32,2#u32⟩,⟨0#u32,3#u32⟩] (by simp; scalar_tac)⟩
  match (bald_gc_unwind.chase.chase_waiting marks (.from [group] (by simp; scalar_tac)) 0#usize
      (.from [((⟨0#u32,1#u32⟩ : InputSectionId),0#u32,0#u32),(⟨0#u32,2#u32⟩,0#u32,1#u32)] (by simp; scalar_tac))
      (.from [false,false] (by simp; scalar_tac)) (.from [⟨0#u32,1#u32⟩] (by simp; scalar_tac)) [1]).match with
  | .ok (_,_,m) => some m
  | _ => none
def Chased.claim := Chased
def Chased.list := Chased

/-- The steps when each pass marks something: a pass is 1, a drain is 2, and the end is 3. How many there are, and the last. -/
def LastRound : Option (Nat × Option Nat) :=
  let steps : bald_gc_unwind.chase.Rounds (List Nat) := ⟨fun s => ok (true,s ++ [1]),fun s => ok (s ++ [2]),fun s => ok (s ++ [3])⟩
  match (bald_gc_unwind.chase.settle steps []).match with
  | .ok s => some (s.length,s.getLast?)
  | _ => none

/-- One step over the group in which 1 keeps 2, and 3 keeps 4, when 1 is live. -/
def FollowedGroup : Option (List Nat) :=
  match (bald_gc_unwind.chase.follow_group marks group (.new _) [1]).match with
  | .ok (_,m) => some m
  | _ => none

def FollowedShared : Option (List Nat) :=
  match (bald_gc_unwind.chase.follow_shared marks group (.from [false,false] (by simp; scalar_tac)) (.new _) [1]).match with
  | .ok (_,_,m) => some m
  | _ => none

/-- The function and the index of each record that waits. -/
def WaitingRows : Option (List (Nat × Nat)) :=
  match (bald_gc_unwind.chase.waiting_records marks group 0#u32 [1]).match with
  | .ok rows => some (rows.val.map fun r => (r.1.section.val,r.2.2.val))
  | _ => none

/-- Marks on one thread, with an entry in the log for each parallel part: 100 for `follow_groups`, 200 for a drain
and 300 for `waiting`. Metadata names section 5. -/
private def logged : bald_gc_unwind.late.Late (List Nat) :=
  ⟨⟨marks,fun m _ => ok (.new _,m ++ [100]),fun m _ => ok (m ++ [200]),fun _ _ => ok (.new _)⟩,
    fun m => ok (if 5 ∈ m then .new _ else .from [⟨0#u32,5#u32⟩] (by simp; scalar_tac),if 5 ∈ m then m else m ++ [5])⟩

/-- Section 1 is live. The first pass marks 2, and the second marks nothing. -/
def OneGroup : Option (List Nat) :=
  match (bald_gc_unwind.conditional.fixpoint logged.conditionalPassesInst [1] (.from [group] (by simp; scalar_tac)) 1#usize).match with
  | .ok m => some m
  | _ => none

/-- The same if the group is the shared one. -/
def SharedGroup : Option (List Nat) :=
  match (bald_gc_unwind.conditional.fixpoint logged.conditionalPassesInst [1] (.from [group] (by simp; scalar_tac)) 0#usize).match with
  | .ok m => some m
  | _ => none

/-- The last marking without groups: the late roots, then what metadata names. -/
def LateSteps : Option (List Nat) :=
  match (bald_gc_unwind.late.mark_late logged [] (.new _) 0#usize (.new _) true true).match with
  | .ok m => some m
  | _ => none

/-- The end of a marking with section 2 as a late root and nothing else to follow. -/
def LateRoot : Option (List Nat) :=
  let all : bald_gc_unwind.roots.Roots (List Nat) := ⟨fun _ _ => ok true,fun m s => ok (true,m ++ [s.section.val])⟩
  match (bald_gc_unwind.late.finish_marks logged all [] (.from [⟨0#u32,2#u32⟩] (by simp; scalar_tac)) (.new _) 0#usize (.new _) false false).match with
  | .ok m => some m
  | _ => none

/-- The marks from a list of sections 1 and 2, of which the link keeps 1. -/
def RootsOnly : Option (List Nat) :=
  let odd : bald_gc_unwind.roots.Roots (List Nat) := ⟨fun _ s => ok (decide (s.section.val % 2 = 1)),fun m s => ok (true,m ++ [s.section.val])⟩
  match (bald_gc_unwind.roots.mark_roots odd (.from [⟨0#u32,1#u32⟩,⟨0#u32,2#u32⟩] (by simp; scalar_tac)) (.new _) []).match with
  | .ok (_,m) => some m
  | _ => none

/-- Sections 1, 3 and 4 of five are a group. The next member after each section. -/
def GroupMembers : Option (List (Option Nat)) :=
  match (bald_gc_state.link_members (.from (List.replicate 5 4294967295#u32) (by simp; scalar_tac))
      (.from [1#u32,3#u32,4#u32] (by simp; scalar_tac))).match with
  | .ok next => some (next.val.map fun n => if n = 4294967295#u32 then none else some n.val)
  | _ => none

/-! Section 2 and 3 describe section 1, and section 4 describes section 2. Section 5 describes none. -/

private def orderedHeader (flags : Std.U64) (link : Std.U32) : bald_elf_abi.Shdr :=
  ⟨0#u32,1#u32,flags,0#u64,0#u64,0#u64,link,0#u32,1#u64,0#u64⟩

private def orderedSections : Slice bald_elf_abi.Shdr :=
  .from [orderedHeader 0#u64 0#u32,orderedHeader 2#u64 0#u32,orderedHeader 130#u64 1#u32,orderedHeader 130#u64 1#u32,
    orderedHeader 130#u64 2#u32,orderedHeader 130#u64 0#u32] (by simp; scalar_tac)

/-- The records, as section, start and length, and the list that they divide. -/
def OwnedRuns : Option (List (Nat × Nat × Nat) × List Nat) :=
  match (bald_gc_unwind.ArmedFdeGroup.add_all ⟨.from [] (by simp),.from [] (by simp)⟩ 7#u32 orderedSections).match with
  | .ok group => some (group.fdes.val.map fun f => (f.func.section.val,f.lsda_start.val,f.lsda_len.val),
      group.lsdas.val.map (·.section.val))
  | _ => none
def OwnerOfNone := OwnedRuns

/-- Section 1 is dropped. Section 2 describes it, and section 3 describes section 2. -/
def SweptOwners : Option (List Bool) :=
  match (bald_gc_state.drop_followers 7#u32 (.from [orderedHeader 0#u64 0#u32,orderedHeader 0#u64 0#u32,orderedHeader 128#u64 1#u32,
      orderedHeader 128#u64 2#u32] (by simp; scalar_tac)) (.from [false,true,false,false] (by simp; scalar_tac)) live).match with
  | .ok (_,mask) => some mask.val
  | _ => none

/-! What the parser notes for a loaded `.eh_frame` and for an unloaded note with that name: whether GC reads it, and whether it is pinned, `.eh_frame` or `.sframe`. -/

private def notedClass (type : Std.U32) (flags : Std.U64) : Result (Bool × Option (Bool × Bool × Bool)) := do
  let header : bald_elf_abi.Shdr := ⟨0#u32,type,flags,0#u64,0#u64,32#u64,0#u32,0#u32,1#u64,0#u64⟩
  let c ← bald_section_class.SectionClass.of header
  let c ← bald_section_class.SectionClass.with_gc_name c
    (.from [46#u8,101#u8,104#u8,95#u8,102#u8,114#u8,97#u8,109#u8,101#u8] (by simp; scalar_tac)) header
  let source ← bald_section_class.SectionClass.gc_source c
  let facts ← bald_section_class.SectionClass.gc_name c
  ok (source,facts)

def NotedClass : Option (List (Bool × Option (Bool × Bool × Bool))) :=
  match (do let a ← notedClass 1#u32 2#u64; let b ← notedClass 7#u32 0#u64; ok [a,b]).match with
  | .ok out => some out
  | _ => none

def NotedClass.note := NotedClass

/-! In file 0, section 2 has SHF_LINK_ORDER and describes section 1. The unwind record of file 1 is about section 1 and names section 2 and a global in section 1
of file 0. -/

private def linked : bald_input_types.ObjectFile := { file with
  sections := .from [orderedHeader 0#u64 0#u32,orderedHeader 6#u64 0#u32,orderedHeader 130#u64 1#u32] (by simp; scalar_tac)
  symbols := .new _, shndx_ext := .new _, first_global := 0#usize, may_have_link_order := true, link_order_sections := .from [2#u32] (by simp; scalar_tac) }
private def unwound : bald_input_types.ObjectFile := { linked with
  symbols := .from [symbol 0#u16,symbol 1#u16,symbol 2#u16,symbol 0#u16] (by simp; scalar_tac)
  first_global := 3#usize, may_have_link_order := false, link_order_sections := .new _ }
private def graphs : bald_gc_edges.GcFileEdges := ⟨.new _,.from [0#u32,0#u32,0#u32,0#u32] (by simp; scalar_tac),.new _⟩
private def early : GcEarly where
  storage := ()
  pre := ⟨.from [graphs,graphs] (by simp; scalar_tac),.from [.new _,.from [8#u64] (by simp; scalar_tac)] (by simp; scalar_tac),
    .from [.from [0#u32] (by simp; scalar_tac),.from [0#u32,1#u32] (by simp; scalar_tac)] (by simp; scalar_tac),
    .from [.new _,.from [1#u32,2#u32,2#u32,3#u32] (by simp; scalar_tac)] (by simp; scalar_tac),
    .from [⟨1#u32,(0#u32 : Std.U32),(4#u32 : Std.U32)⟩] (by simp; scalar_tac),.new _,.new _,.new _⟩
  live := ⟨.new _,.new _,.new _⟩
  worklist := .from [⟨1#u32,1#u32⟩] (by simp; scalar_tac)
  targets := .from [.new _,.from [(2#u64 : Std.U64)] (by simp; scalar_tac)] (by simp; scalar_tac)
  rings := .new _
  fdes := ⟨.new _,false⟩
  cache := .new _
  def_sections := .new _

/-- The worklist after `drain_pre`, which empties the one it gets, and the records of each group: the function, and what it keeps. -/
def DrainedStep : Option (List (Nat × Nat) × List (List ((Nat × Nat) × Nat × Nat) × List (Nat × Nat))) :=
  let id (i : bald_input_types.InputSectionId) : Nat × Nat := (i.file.val,i.section.val)
  match (gc_drain .alone early (.from [linked,unwound] (by simp; scalar_tac))).match with
  | .ok out => some (out.worklist.val.map id,out.fdes.groups.val.map fun g =>
      (g.fdes.val.map fun f => (id f.func,f.lsda_start.val,f.lsda_len.val),g.lsdas.val.map id))
  | _ => none
def DrainedStep.order := DrainedStep
def DrainedStep.table := DrainedStep
def DrainedStep.number := DrainedStep
def DrainedStep.groups := DrainedStep

/-- Sections 1 and 2 of both files can go, and only section 2 of file 0 has a mark. It describes section 1. The masks after both passes. -/
def SweptPasses : Option (List (Option (List Bool))) :=
  let live : bald_gc_state.Live := ⟨.from [0#u32,3#u32,6#u32] (by simp; scalar_tac),.from [((4#u64 : Std.U64),fun _ => 4#u64)] (by simp; scalar_tac),.new _⟩
  let files := .from [linked,unwound] (by simp; scalar_tac)
  let pre := { early.pre with collectable := .from [.from [6#u64] (by simp; scalar_tac),.from [6#u64] (by simp; scalar_tac)] (by simp; scalar_tac) }
  match (do let (_,masks) ← bald_gc_state.sweep_pre .alone pre live files (.from [none,none] (by simp; scalar_tac))
            bald_gc_state.sweep_link_order .alone files masks live).match with
  | .ok (_,masks) => some (masks.val.map (·.map (·.val)))
  | _ => none
def SweptPasses.follow := SweptPasses

/-- What `file_pre` returns for a file: where the edges of each section start, and the edges. -/
private def tables (object : bald_input_types.ObjectFile) : Option (List Nat × List Nat) :=
  match (bald_gc_pre.file_pre .alone () () object).match with
  | .ok (.Ok f) => some (f.edges.offsets.val.map (·.val),f.edges.edges.val.map (UScalar.val (ty := .U32)))
  | _ => none

private def loaded : bald_input_types.ObjectFile := { scanned with
  sections := .from (List.replicate 2 ⟨0#u32,1#u32,2#u64,0#u64,0#u64,32#u64,0#u32,0#u32,1#u64,0#u64⟩) (by simp; scalar_tac)
  sec_class := .from (List.replicate 2 (49#u8 : Std.U8)) (by simp; scalar_tac)
  alloc_rela_count := 8#usize }

/-- The first section refers to section 3 and to the global, which gets slot 0, and the second to the global and to section 70000. -/
def FileTables : Option (List Nat × List Nat) := tables loaded

def FileTables.end := FileTables

private def pair : Slice bald_input_types.ObjectFile :=
  .from [loaded,{loaded with sec_class := .from [(49#u8 : Std.U8),81#u8] (by simp; scalar_tac)}] (by simp; scalar_tac)

private def all (made : Result (core.result.Result bald_gc_pre.GcPre anyhow.Error)) : Option (List (List Nat) × List (Nat × Nat) × List (Nat × Nat × Nat)) :=
  match made.match with
  | .ok (.Ok p) => some (p.per_file.val.map (fun g : bald_gc_edges.GcFileEdges => g.edges.val.map (UScalar.val (ty := .U32))),
      p.pinned.val.map (fun s : bald_input_types.InputSectionId => (UScalar.val (ty := .U32) s.file,UScalar.val (ty := .U32) s.section)),
      p.fde_groups.val.map (fun g : bald_gc_pre.FdeGroup => (UScalar.val (ty := .U32) g.file,UScalar.val (ty := .U32) g.start,UScalar.val (ty := .U32) g.end)))
  | _ => none

/-- Two files, of which the second has an `.eh_frame`: their edges, the pinned sections, and the groups of unwind records with their files. -/
def AllTables := all (bald_gc_pre.precompute .alone () () pair)

/-- The same, if a thread has scanned the first file, which is input 1. -/
def PipelinedFiles := all do
  let f ← bald_gc_pre.file_pre .alone () () loaded
  match f with
  | .Ok f => bald_gc_pre.precompute_pipelined .alone () () ⟨pair,.from [1#usize,0#usize] (by simp; scalar_tac)⟩ ⟨.from [⟨none⟩,⟨some (some f)⟩] (by simp; scalar_tac)⟩
  | .Err _ => fail .panic

def AllTables.pins := AllTables
def AllTables.groups := AllTables

end GcMarkCases
